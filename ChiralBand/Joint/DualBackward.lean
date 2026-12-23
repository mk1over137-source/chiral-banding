-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualBlock

@[expose] public section

/-!
# Reading a two-handle adjunction from a block

The outer half of the second radial interval, together with the product on
the exterior, gives the full collar. The inner half gives the handle.
Both parametrizations descend through compact-to-Hausdorff quotients.
-/

noncomputable section
namespace Dual
open CapHomology CapHomology.RealHandle LensTower Topology
open scoped unitInterval

namespace Backward

abbrev Params := S1 × S1 × I × I

def face (D : Polar) (s t : S1) (a : I) : Face 1 := ((0, D.q (s,a)), t)

theorem face_onto (D : Polar) (z : Face 1) : ∃ s t a, face D s t a = z := by
  obtain ⟨⟨i,d⟩,t⟩ := z
  obtain ⟨⟨s,a⟩, rfl⟩ := D.onto d
  exact ⟨s,t,a,Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩

def diskParam (D : Polar) : C(Params,Face 1 × I) :=
  ⟨fun z => (face D z.1 z.2.1 z.2.2.1,z.2.2.2), by unfold face; fun_prop⟩

theorem diskQuotient (D : Polar) : IsQuotientMap (diskParam D) := by
  apply (diskParam D).continuous.isClosedMap.isQuotientMap (diskParam D).continuous
  rintro ⟨z,b⟩
  obtain ⟨s,t,a,rfl⟩ := face_onto D z
  exact ⟨(s,t,a,b), rfl⟩

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
  {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j) (B : Block j W)

/-- Forget the first angle at its pole, retaining the entire second radius. -/
theorem coreFactors (D : Polar) : Function.FactorsThrough B.h (diskParam D) := by
  rintro ⟨s,t,a,b⟩ ⟨s',t',a',b'⟩ h
  change (face D s t a,b) = (face D s' t' a',b') at h
  have ha : D.q (s,a) = D.q (s',a') := congrArg (fun z => z.1.1.2) h
  have ht : t = t' := congrArg (fun z => z.1.2) h
  exact (B.eq _ _ _ _ _ _ _ _).mpr
    ⟨((D.eq _ _ _ _).mp ha).1, congrArg Prod.snd h,
      ((D.eq _ _ _ _).mp ha).2, Or.inr ht⟩

def core (D : Polar) : C(Face 1 × I,W) :=
  (diskQuotient D).lift B.h (coreFactors B D)

theorem core_apply (D : Polar) (s t : S1) (a b : I) :
    core B D (face D s t a,b) = B.h (s,t,a,b) :=
  lift_apply (diskQuotient D) B.h (coreFactors B D) (s,t,a,b)

theorem core_eq (D : Polar) (z z' : Face 1) (b b' : I) :
    core B D (z,b) = core B D (z',b') ↔
      b = b' ∧ z.1 = z'.1 ∧ (b = 0 ∨ z.2 = z'.2) := by
  obtain ⟨s,t,a,rfl⟩ := face_onto D z
  obtain ⟨s',t',a',rfl⟩ := face_onto D z'
  rw [core_apply, core_apply, B.eq]
  simp only [face, Prod.mk.injEq, true_and, D.eq]
  tauto

theorem core_seam (x : X) (u : I) (z : Face 1) (b : I) :
    B.p (x,u) = core B D (z,b) ↔ F.i x = F.a z ∧ b = hi u := by
  obtain ⟨s,t,a,rfl⟩ := face_onto D z
  rw [core_apply, B.seam, face, F.seam, and_assoc]

def upper (D : Polar) : C(Face 1 × I,W) :=
  ⟨fun z => core B D (z.1, hi z.2),
    (core B D).continuous.comp (continuous_fst.prodMk (continuous_hi.comp continuous_snd))⟩

theorem upper_inj (D : Polar) : Function.Injective (upper B D) := by
  rintro ⟨z,u⟩ ⟨z',u'⟩ h
  obtain ⟨hu,hd,ht⟩ := (core_eq B D z z' (hi u) (hi u')).mp h
  exact Prod.ext (Prod.ext hd (ht.resolve_left (hi_ne u))) (hi_inj hu)

/-- The two pieces parametrizing the collar in the filled lens space. -/
def base : C((X × I) ⊕ (Face 1 × I),L9 × I) :=
  ⟨Sum.elim (fun p => (F.i p.1,p.2)) (fun q => (F.a q.1,q.2)),
   ((F.i.continuous.comp continuous_fst).prodMk continuous_snd).sumElim
    ((F.a.continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem baseQuotient [CompactSpace X] : IsQuotientMap (base F) := by
  apply (base F).continuous.isClosedMap.isQuotientMap (base F).continuous
  rintro ⟨y,u⟩
  rcases F.cover y with ⟨x,rfl⟩ | ⟨z,rfl⟩
  · exact ⟨.inl (x,u),rfl⟩
  · exact ⟨.inr (z,u),rfl⟩

def preCollar (D : Polar) : C((X × I) ⊕ (Face 1 × I),W) :=
  ⟨_, B.p.continuous.sumElim (upper B D).continuous⟩

theorem upper_seam (x : X) (u : I) (z : Face 1) (v : I) :
    B.p (x,u) = upper B D (z,v) ↔ (F.i x,u) = (F.a z,v) := by
  change B.p (x,u) = core B D (z,hi v) ↔ _
  rw [core_seam F, hi_inj.eq_iff, Prod.mk.injEq, eq_comm (a := v)]

theorem collar_eq (p q : (X × I) ⊕ (Face 1 × I)) :
    preCollar B D p = preCollar B D q ↔ base F p = base F q := by
  rcases p with ⟨x,u⟩|⟨z,u⟩ <;> rcases q with ⟨y,v⟩|⟨w,v⟩
  · change B.p (x,u) = B.p (y,v) ↔ (F.i x,u) = (F.i y,v)
    rw [B.inj.eq_iff, Prod.mk.injEq, Prod.mk.injEq, F.inj.eq_iff]
  · exact upper_seam F B x u w v
  · exact eq_comm.trans ((upper_seam F B y v z u).trans eq_comm)
  · change upper B D (z,u) = upper B D (w,v) ↔ (F.a z,u) = (F.a w,v)
    rw [(upper_inj B D).eq_iff]
    simp only [Prod.mk.injEq, F.emb.injective.eq_iff]

variable [CompactSpace X]

def collar : C(L9 × I,W) :=
  (baseQuotient F).lift (preCollar B D) (fun _ _ h => (collar_eq F B _ _).mpr h)

theorem collar_apply (p : (X × I) ⊕ (Face 1 × I)) :
    collar F B (base F p) = preCollar B D p :=
  lift_apply (baseQuotient F) (preCollar B D) (fun _ _ h => (collar_eq F B _ _).mpr h) p

theorem collar_i (x : X) (u : I) : collar F B (F.i x,u) = B.p (x,u) :=
  collar_apply F B (.inl (x,u))

theorem collar_a (z : Face 1) (u : I) : collar F B (F.a z,u) = core B D (z,hi u) :=
  collar_apply F B (.inr (z,u))

theorem collar_inj : Function.Injective (collar F B) := by
  intro x y h
  obtain ⟨p,rfl⟩ := (baseQuotient F).surjective x
  obtain ⟨q,rfl⟩ := (baseQuotient F).surjective y
  rw [collar_apply, collar_apply] at h
  exact (collar_eq F B _ _).mp h

def handle (D : Polar) : C(Face 1 × I,W) :=
  ⟨fun z => core B D (z.1,lo z.2),
    (core B D).continuous.comp (continuous_fst.prodMk (continuous_lo.comp continuous_snd))⟩

omit [CompactSpace X] in
theorem polar (D : Polar) (z : Face 1) (r : I) (z' : Face 1) (r' : I) :
    handle B D (z,r) = handle B D (z',r') ↔
    r = r' ∧ z.1 = z'.1 ∧ (r = 0 ∨ z.2 = z'.2) := by
  change core B D (z,lo r) = core B D (z',lo r') ↔ _
  rw [core_eq, lo_inj.eq_iff, show lo r = 0 ↔ r = 0 by rw [← lo_zero, lo_inj.eq_iff, lo_zero]]

theorem wall (z : Face 1) : collar F B (F.a z,1) = handle B D (z,1) := by
  rw [collar_a, ← (lo_hi 1 1).mpr ⟨rfl,rfl⟩]
  rfl

theorem seam (x : L9 × I) (z : Face 1) (r : I) :
    collar F B x = handle B D (z,r) ↔ x = (F.a z,1) ∧ r = 1 := by
  constructor
  · intro h
    have hr : r = 1 := by
      obtain ⟨y,u⟩ := x
      rcases F.cover y with ⟨w,rfl⟩ | ⟨v,rfl⟩
      · rw [collar_i] at h
        exact ((lo_hi r u).mp ((core_seam F B w u z (lo r)).mp h).2).1
      · rw [collar_a] at h
        exact ((lo_hi r u).mp ((core_eq B D v z (hi u) (lo r)).mp h).1.symm).1
    subst r
    exact ⟨collar_inj F B (h.trans (wall F B z).symm),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact wall F B z

theorem onto : Function.Surjective (Sum.elim (collar F B) (handle B D)) := by
  intro w
  rcases B.cover w with ⟨⟨x,u⟩,rfl⟩ | ⟨⟨s,t,a,b⟩,rfl⟩
  · exact ⟨.inl (F.i x,u),collar_i F B x u⟩
  · rcases splitRad b with ⟨r,rfl⟩ | ⟨u,rfl⟩
    · exact ⟨.inr (face D s t a,r),core_apply B D s t a (lo r)⟩
    · exact ⟨.inl (F.a (face D s t a),u),
        (collar_a F B _ _).trans (core_apply B D s t a (hi u))⟩

variable [T2Space W]

def adjunction : Adjunction W L9 1 where
  attach := F.a
  collar := collar F B
  handle := handle B D
  embedded := collar_inj F B
  solidTori := F.emb
  seam := seam F B
  polar := polar B D
  quotient := by
    have hc := (collar F B).continuous.sumElim (handle B D).continuous
    exact hc.isClosedMap.isQuotientMap hc (onto F B)

@[simp] theorem attach_eq : (adjunction F B).attach = F.a := rfl

theorem collar_exterior (x : X) (u : I) :
    (adjunction F B).collar (F.i x,u) = B.p (x,u) := collar_i F B x u

theorem collar_torus (s t : S1) (a u : I) :
    (adjunction F B).collar (F.a ((0,D.q (s,a)),t),u) = B.h (s,t,a,hi u) :=
  (collar_a F B _ _).trans (core_apply B D s t a (hi u))

end Backward

end Dual
