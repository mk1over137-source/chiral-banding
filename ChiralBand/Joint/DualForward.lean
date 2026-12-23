-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualBlock

@[expose] public section

/-!
# A single block for the handle and the solid-torus part of its collar

The lower radial half parametrizes the attached handle. The upper half
runs backwards down the collar of its attaching solid torus. Gluing their
compact parameter spaces along the common radius-one ends gives one
continuous block parametrization. Its remaining collar is over the exterior.
-/
noncomputable section
namespace Dual
open CapHomology CapHomology.RealHandle LensTower Topology
open scoped unitInterval

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
  {D : Polar} {j : C(S1 × S1, X)}

namespace Forward

abbrev Params := S1 × S1 × I × I

def half (f : I → I) (v : Params) : Params := (v.1,v.2.1,v.2.2.1,f v.2.2.2)

theorem half_continuous {f : I → I} (hf : Continuous f) : Continuous (half f) := by
  unfold half
  fun_prop

def join : C(Params ⊕ Params,Params) :=
  ⟨_, (half_continuous continuous_lo).sumElim (half_continuous continuous_hi)⟩

theorem quotient : IsQuotientMap join := by
  apply join.continuous.isClosedMap.isQuotientMap join.continuous
  rintro ⟨s,t,a,b⟩
  rcases splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
  · exact ⟨.inl (s,t,a,r),rfl⟩
  · exact ⟨.inr (s,t,a,u),rfl⟩

def lower (D : Polar) (A : Adjunction W L9 1) : C(Params,W) :=
  ⟨fun z => A.handle (((0,D.q (z.1,z.2.2.1)),z.2.1),z.2.2.2),by fun_prop⟩

def upper (D : Polar) (A : Adjunction W L9 1) : C(Params,W) :=
  ⟨fun z => A.collar (A.attach ((0,D.q (z.1,z.2.2.1)),z.2.1),z.2.2.2),by fun_prop⟩

def both (D : Polar) (A : Adjunction W L9 1) : C(Params ⊕ Params,W) :=
  ⟨_, (lower D A).continuous.sumElim (upper D A).continuous⟩

theorem agrees (D : Polar) (A : Adjunction W L9 1) :
    Function.FactorsThrough (both D A) join := by
  rintro (⟨s,t,a,r⟩|⟨s,t,a,u⟩) (⟨s',t',a',r'⟩|⟨s',t',a',u'⟩) he
  · change (s,t,a,lo r) = (s',t',a',lo r') at he
    simp only [Prod.mk.injEq,lo_inj.eq_iff] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl
  · change (s,t,a,lo r) = (s',t',a',hi u') at he
    simp only [Prod.mk.injEq,lo_hi] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    exact ((A.seam _ _ _).mpr ⟨rfl,rfl⟩).symm
  · change (s,t,a,hi u) = (s',t',a',lo r') at he
    have e := he.symm
    simp only [Prod.mk.injEq,lo_hi] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    exact (A.seam _ _ _).mpr ⟨rfl,rfl⟩
  · change (s,t,a,hi u) = (s',t',a',hi u') at he
    simp only [Prod.mk.injEq,hi_inj.eq_iff] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl

def h (D : Polar) (A : Adjunction W L9 1) : C(Params,W) :=
  quotient.lift _ (agrees D A)

theorem h_lo (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a r : I) :
    h D A (s,t,a,lo r) = A.handle (((0,D.q (s,a)),t),r) :=
  lift_apply quotient _ (agrees D A) (.inl (s,t,a,r))

theorem h_hi (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a u : I) :
    h D A (s,t,a,hi u) = A.collar (A.attach ((0,D.q (s,a)),t),u) :=
  lift_apply quotient _ (agrees D A) (.inr (s,t,a,u))

theorem collar_radius (D : Polar) (A : Adjunction W L9 1) (y : L9) (u : I)
    (s t : S1) (a b : I) (e : A.collar (y,u) = h D A (s,t,a,b)) : b = hi u := by
  rcases splitRad b with ⟨r,rfl⟩|⟨v,rfl⟩
  · rw [h_lo,A.seam] at e
    exact (lo_hi r u).mpr ⟨e.2,congrArg Prod.snd e.1⟩
  · rw [h_hi] at e
    exact congrArg hi (congrArg Prod.snd (A.embedded e)).symm

theorem same_radius (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a b : I)
    (s' t' : S1) (a' b' : I) (e : h D A (s,t,a,b) = h D A (s',t',a',b')) :
    b = b' := by
  rcases splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
  · rcases splitRad b' with ⟨r',rfl⟩|⟨u',rfl⟩
    · rw [h_lo,h_lo,A.polar] at e
      exact congrArg lo e.1
    · rw [h_hi] at e
      exact collar_radius D A _ _ _ _ _ _ e.symm
  · rw [h_hi] at e
    exact (collar_radius D A _ _ _ _ _ _ e).symm

theorem h_eq (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a b : I)
    (s' t' : S1) (a' b' : I) :
    h D A (s,t,a,b) = h D A (s',t',a',b') ↔
      a = a' ∧ b = b' ∧ (a = 0 ∨ s = s') ∧ (b = 0 ∨ t = t') := by
  by_cases hb : b = b'
  · subst b'
    rcases splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
    · have hz : lo r = 0 ↔ r = 0 := by rw [← lo_zero,lo_inj.eq_iff,lo_zero]
      rw [h_lo,h_lo,A.polar]
      simp only [Prod.mk.injEq,D.eq,hz,true_and,and_assoc]
    · rw [h_hi,h_hi,A.embedded.eq_iff]
      simp only [Prod.mk.injEq,A.solidTori.injective.eq_iff,D.eq,hi_ne,true_and,
        false_or,and_true,and_assoc]
  · exact iff_of_false (fun e => hb (same_radius D A _ _ _ _ _ _ _ _ e)) (fun e => hb e.2.1)

variable (F : Filling D j) (A : Adjunction W L9 1) (ha : A.attach = F.a)

def p : C(X × I,W) := ⟨fun z => A.collar (F.i z.1,z.2),by fun_prop⟩

theorem inj : Function.Injective (p F A) := by
  intro x y e
  have eq := A.embedded e
  exact Prod.ext (F.inj (congrArg Prod.fst eq)) (congrArg (fun z : L9 × I => z.2) eq)

include ha in
theorem seam (x : X) (u : I) (s t : S1) (a b : I) :
    p F A (x,u) = h D A (s,t,a,b) ↔ x = j (s,t) ∧ a = 1 ∧ b = hi u := by
  by_cases hb : b = hi u
  · subst b
    change A.collar (F.i x,u) = _ ↔ _
    rw [h_hi,ha,A.embedded.eq_iff,Prod.mk.injEq,F.seam]
    simp
  · exact iff_of_false (fun e => hb (collar_radius D A (F.i x) u _ _ _ _ e)) (fun e => hb e.2.2)

theorem faceOnto (D : Polar) (z : Face 1) :
    ∃ s t a, z = ((0,D.q (s,a)),t) := by
  rcases z with ⟨⟨m,d⟩,t⟩
  obtain ⟨⟨s,a⟩,rfl⟩ := D.onto d
  exact ⟨s,t,a,by rw [Subsingleton.elim m 0]⟩

include ha in
theorem cover (w : W) : (∃ z, p F A z = w) ∨ (∃ z, h D A z = w) := by
  obtain ⟨⟨y,u⟩|⟨z,r⟩,rfl⟩ := A.quotient.surjective w
  · rcases F.cover y with ⟨x,rfl⟩|⟨z,rfl⟩
    · exact Or.inl ⟨(x,u),rfl⟩
    · obtain ⟨s,t,a,rfl⟩ := faceOnto D z
      exact Or.inr ⟨(s,t,a,hi u),by rw [h_hi,ha]; rfl⟩
  · obtain ⟨s,t,a,rfl⟩ := faceOnto D z
    exact Or.inr ⟨(s,t,a,lo r),h_lo D A s t a r⟩

/-- The exterior cylinder together with the enlarged handle. -/
def block (ha : A.attach = F.a) : Block j W where
  p := p F A
  h := h D A
  inj := inj F A
  cover := cover F A ha
  seam := seam F A ha
  eq := h_eq D A

theorem block_p (x : X) (u : I) :
    (block F A ha).p (x,u) = A.collar (F.i x,u) := rfl

theorem block_lo (s t : S1) (a r : I) :
    (block F A ha).h (s,t,a,lo r) = A.handle (((0,D.q (s,a)),t),r) :=
  h_lo D A s t a r

theorem block_hi (s t : S1) (a u : I) :
    (block F A ha).h (s,t,a,hi u) = A.collar (F.a ((0,D.q (s,a)),t),u) := by
  change h D A _ = _
  rw [h_hi,ha]

theorem block_torus (s t : S1) (a : I) :
    (block F A ha).h (s,t,a,1) = A.collar (F.a ((0,D.q (s,a)),t),0) := by
  have hz : hi 0 = 1 := by rw [hi,lo_zero,unitInterval.symm_zero]
  rw [← hz]
  exact block_hi F A ha s t a 0

end Forward

end Dual
