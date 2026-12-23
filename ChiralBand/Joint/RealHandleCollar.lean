-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleBase

@[expose] public section

noncomputable section
open Topology unitInterval
namespace CapHomology.RealHandle

theorem deform {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {q : C(X,Y)} (hq : IsQuotientMap q) (f g : C(Y,Y)) (H : C(X,C(I,Y)))
    (hc : Function.FactorsThrough H q)
    (a : ∀ x, H x 0 = f (q x)) (b : ∀ x, H x 1 = g (q x)) :
    ∃ h : ContinuousMap.Homotopy f g, ∀ t x, h (t,q x) = H x t := by
  let K := hq.lift H hc
  have hk : ∀ x, K (q x) = H x := lift_apply hq H hc
  refine ⟨⟨⟨fun p => K p.2 p.1,
    (ContinuousMap.continuous_uncurry_of_continuous K).comp continuous_swap⟩, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact (DFunLike.congr_fun (hk x) 0).trans (a x)
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact (DFunLike.congr_fun (hk x) 1).trans (b x)
  · exact fun t x => DFunLike.congr_fun (hk x) t

namespace Adjunction
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ} (A : Adjunction W L k)

abbrev Pos := Set.Ioi (0 : I)
def top : Pos := ⟨1,show (0:I) < 1 from zero_lt_one⟩

def base : C(L × I,A.U) := by
  refine ⟨fun x => ⟨A.collar x, ?_⟩, ?_⟩
  · change 0 < A.radius (A.collar x)
    simp
  · exact A.collar.continuous.subtype_mk _

def shell : C(Face k × Pos,A.U) := by
  refine ⟨fun x => ⟨A.handle (x.1,x.2), ?_⟩, ?_⟩
  · change 0 < A.radius (A.handle (x.1,x.2))
    rw [radius_handle]
    exact x.2.property
  · exact (A.handle.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _

theorem wall (z : Face k) : A.shell (z,top) = A.base (A.attach z,1) :=
  Subtype.ext ((A.seam _ _ _).mpr ⟨rfl,rfl⟩).symm

def qU : C((L × I) ⊕ (Face k × Pos),A.U) :=
  ⟨_, A.base.continuous.sumElim A.shell.continuous⟩

theorem quotientU : IsQuotientMap A.qU := by
  refine restrictQuotient A.quotientGlue A.qU.continuous
    (Sum.map id (Prod.map id Subtype.val))
    (IsOpenMap.id.sumMap (IsOpenMap.id.prodMap isOpen_Ioi.isOpenMap_subtypeVal))
    (by rintro (x|x) <;> rfl) ?_
  rintro (x|⟨z,r⟩) h
  · exact ⟨.inl x,rfl⟩
  · change 0 < A.radius (A.handle (z,r)) at h
    rw [radius_handle] at h
    exact ⟨.inr (z,⟨r,h⟩), rfl⟩

theorem matchU {T : Type} (g : (L × I) ⊕ (Face k × Pos) → T)
    (h : ∀ z, g (.inr (z,top)) = g (.inl (A.attach z,1))) :
    Function.FactorsThrough g A.qU := by
  rintro (x|⟨z,r⟩) (y|⟨w,s⟩) he
  · exact congrArg (fun u => g (.inl u)) (A.embedded (congrArg Subtype.val he))
  · obtain ⟨rfl,hs⟩ := (A.seam x w s).mp (congrArg Subtype.val he)
    rw [show s = top from Subtype.ext hs, h]
  · obtain ⟨rfl,hr⟩ := (A.seam y z r).mp (congrArg Subtype.val he.symm)
    rw [show r = top from Subtype.ext hr, h]
  · obtain ⟨hrs,hzw,h'⟩ := (A.polar z r w s).mp (congrArg Subtype.val he)
    have hθ := h'.resolve_left (ne_of_gt (show (0:I) < r.val from r.property))
    rw [show r = s from Subtype.ext hrs, show z = w from Prod.ext hzw hθ]

def preBack : C((L × I) ⊕ (Face k × Pos), L × I) :=
  ⟨Sum.elim id (fun x => (A.attach x.1,1)), continuous_id.sumElim
    ((A.attach.continuous.comp continuous_fst).prodMk continuous_const)⟩

def back : C(A.U,L × I) :=
  A.quotientU.lift A.preBack (A.matchU _ (fun _ => rfl))

@[simp] theorem back_base (x : L × I) : A.back (A.base x) = x :=
  lift_apply A.quotientU _ (A.matchU A.preBack (fun _ => rfl)) (.inl x)

@[simp] theorem back_shell (z : Face k) (r : Pos) :
    A.back (A.shell (z,r)) = (A.attach z,1) :=
  lift_apply A.quotientU _ (A.matchU A.preBack (fun _ => rfl)) (.inr (z,r))

def slide (p : Pos × I) : Pos :=
  ⟨max p.1.val (σ p.2),show (0:I) < max p.1.val (σ p.2) from
    lt_of_lt_of_le (show (0:I) < p.1.val from p.1.property) (le_max_left _ _)⟩

theorem continuous_slide : Continuous slide :=
  by unfold slide; fun_prop

@[simp] theorem slide_top (t : I) : slide (top,t) = top :=
  Subtype.ext (max_eq_left le_one')

@[simp] theorem slide_zero (r : Pos) : slide (r,0) = top :=
  Subtype.ext (by change max r.val (σ 0) = 1; rw [symm_zero, max_eq_right le_one'])

@[simp] theorem slide_one (r : Pos) : slide (r,1) = r :=
  Subtype.ext (by change max r.val (σ 1) = r.val; rw [symm_one, max_eq_left nonneg'])

def expand : C((L × I) ⊕ (Face k × Pos), C(I,A.U)) := by
  let F : C((L × I) × I,A.U) := ⟨fun p => A.base p.1, A.base.continuous.comp continuous_fst⟩
  let G : C((Face k × Pos) × I,A.U) :=
    ⟨fun p => A.shell (p.1.1,slide (p.1.2,p.2)), A.shell.continuous.comp
      (continuous_fst.fst.prodMk (continuous_slide.comp
        (continuous_fst.snd.prodMk continuous_snd)))⟩
  exact ⟨_, F.curry.continuous.sumElim G.curry.continuous⟩

theorem retractU :
    ∃ H : ContinuousMap.Homotopy (A.base.comp A.back) (ContinuousMap.id A.U),
      ∀ t x, H (t,A.base x) = A.base x := by
  have h : Function.FactorsThrough A.expand A.qU := by
    apply A.matchU
    intro z
    ext1 t
    change A.shell (z,slide (top,t)) = A.base (A.attach z,1)
    rw [slide_top, wall]
  have a : ∀ x, A.expand x 0 = A.base (A.back (A.qU x)) := by
    rintro (x|⟨z,r⟩)
    · change A.base x = A.base (A.back (A.base x))
      rw [back_base]
    · change A.shell (z,slide (r,0)) = A.base (A.back (A.shell (z,r)))
      rw [slide_zero,wall,back_shell]
  have b : ∀ x, A.expand x 1 = A.qU x := by
    rintro (x|⟨z,r⟩)
    · rfl
    · change A.shell (z,slide (r,1)) = A.shell (z,r)
      rw [slide_one]
  obtain ⟨H,hH⟩ := deform A.quotientU (A.base.comp A.back) (.id _) A.expand h a b
  exact ⟨H,fun t x => hH t (.inl x)⟩

def spine : C(L,A.U) :=
  ⟨fun x => A.base (x,0),A.base.continuous.comp (continuous_id.prodMk continuous_const)⟩

def proj : C(A.U,L) := ⟨fun x => (A.back x).1,A.back.continuous.fst⟩

@[simp] theorem back_spine (x : L) : A.back (A.spine x) = (x,0) := A.back_base _
@[simp] theorem proj_spine (x : L) : A.proj (A.spine x) = x :=
  congrArg Prod.fst (A.back_spine x)

theorem spineRetract :
    ∃ H : ContinuousMap.Homotopy (A.spine.comp A.proj) (ContinuousMap.id A.U),
      ∀ t x, H (t,A.spine x) = A.spine x := by
  obtain ⟨G,hG⟩ := A.retractU
  let F : ContinuousMap.Homotopy (A.spine.comp A.proj) (A.base.comp A.back) :=
    ⟨⟨fun p => A.base ((A.back p.2).1,p.1 * (A.back p.2).2), by fun_prop⟩,
       fun x => by simp [spine, proj], fun x => by simp⟩
  have hF (u : I) (x : L) : F (u,A.spine x) = A.spine x := by
    change A.base ((A.back (A.spine x)).1,u * (A.back (A.spine x)).2) = A.spine x
    rw [back_spine, show u * (x,(0 : I)).2 = 0 from mul_zero u]
    rfl
  refine ⟨F.trans G,fun t x => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hF _ x
  · exact hG _ (x,0)

end Adjunction
end CapHomology.RealHandle
