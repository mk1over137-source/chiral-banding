-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchNest
public import ChiralBand.Joint.GlobalOrthogonal
public import ChiralBand.Joint.NaturalDescend

@[expose] public section

/-! The cyclic permutation of sheets in the cubic equation, extended across
both cones. This differs from the free action used in constructing the cover. -/
noncomputable section
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower Topology
open scoped unitInterval

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A]
  (g : C(L,A)) (r : C(A,A)) (s : C(L,L)) (comm : ∀ x, r (g x) = g (s x))

def rotateCone (comm : ∀ x, r (g x) = g (s x)) : C(Cone g,Cone g) :=
  desc (pt L) g (ContinuousMap.const _ (vertex g)) ((includeCap g).comp r)
    ⟨fun z => mid (pt L) g (s z.1,z.2),
      (mid_cont _ _).comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; rw [ContinuousMap.coe_mk,mid_zero]; rfl)
    (by intro l; rw [ContinuousMap.coe_mk,mid_one,ContinuousMap.comp_apply,comm]; rfl)

theorem rotate_center (l : L) (t : J) :
    rotateCone g r s comm (center (pt L) g l t) = center (pt L) g (s l) t := by
  rw [← mid_center,rotateCone,desc_mid,ContinuousMap.coe_mk,mid_center]

theorem rotate_cube (hin : Function.Injective g) (hr : ∀ x, r (r (r x)) = x)
    (x : Cone g) :
    rotateCone g r s comm (rotateCone g r s comm (rotateCone g r s comm x)) = x := by
  apply DoubleCyl.cases (pt L) g x
  · rintro ⟨⟩; rfl
  · intro a
    exact congrArg (includeCap g) (hr a)
  · intro l t
    have h : s (s (s l)) = l := by
      apply hin
      rw [← comm,← comm,← comm,hr]
    rw [rotate_center,rotate_center,rotate_center,h]

theorem restrict_rotation (hg : IsEmbedding g) (h : ∀ x, r (g x) ∈ Set.range g) :
    ∃ v : C(L,L), ∀ x, r (g x) = g (v x) := by
  choose v hv using h
  have c : Continuous v := by
    rw [hg.continuous_iff]
    convert r.continuous.comp g.continuous using 1
    exact funext hv
  exact ⟨⟨v,c⟩,fun x => (hv x).symm⟩

def sheet (h : H) : C(Shell,Shell) :=
  ⟨fun p => ⟨(p.val.1,p.val.2.1,root h * p.val.2.2),by
    change (root h * p.val.2.2)^3 = rhs p.val.1 p.val.2.1
    rw [mul_pow,root_cube,one_mul,p.prop]⟩,by fun_prop⟩

theorem sheet_cube (h : H) (x : Shell) : sheet h (sheet h (sheet h x)) = x := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  change root h * (root h * (root h * x.val.2.2)) = x.val.2.2
  rw [← mul_assoc,← mul_assoc,← sq,← pow_succ,root_cube,one_mul]

theorem innerEmbeddingAll : IsEmbedding (seams inner) := by
  refine ((seams inner).continuous.isClosedEmbedding ?_).isEmbedding
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  exact Prod.ext ((inner_eq_iff i j x y).mp he).1 ((inner_eq_iff i j x y).mp he).2

theorem inner_res (h : H) :
    ∃ v : C(Seams,Seams), ∀ x, sheet h (seams inner x) = seams inner (v x) := by
  apply restrict_rotation _ _ innerEmbeddingAll
  intro x
  obtain ⟨i,y,e⟩ := (mem_inner_iff (sheet h (seams inner x))).mpr rfl
  exact ⟨(i,y),e⟩

theorem outer_res (h : H) : ∃ v : C(L3,L3), ∀ x, sheet h (outer x) = outer (v x) := by
  apply restrict_rotation _ _ outerEmbedding.isEmbedding
  intro x
  apply (mem_outer_iff _).mpr
  exact (mem_outer_iff (outer x)).mp ⟨x,rfl⟩

def innerRot (h : H) : C(Cone (seams inner),Cone (seams inner)) :=
  rotateCone (seams inner) (sheet h) _ (inner_res h).choose_spec

theorem outer_comm (h : H) (x : L3) :
    innerRot h (shellOuter x) = shellOuter ((outer_res h).choose x) :=
  congrArg (includeCap (seams inner)) ((outer_res h).choose_spec x)

def spinCone (h : H) : C(ShellCone,ShellCone) :=
  rotateCone shellOuter (innerRot h) _ (outer_comm h)

theorem spinCone_cube (h : H) (x : ShellCone) :
    spinCone h (spinCone h (spinCone h x)) = x := by
  apply rotate_cube
  · intro x y e
    apply outer_injective
    change Sum.inr (Sum.inl (outer x) : Shell ⊕ Seams × J) =
      (Sum.inr (Sum.inl (outer y)) : Unit ⊕ Shell ⊕ Seams × J) at e
    exact Sum.inl.inj (Sum.inr.inj e)
  · exact rotate_cube _ _ _ _ innerEmbeddingAll.injective (sheet_cube h)

def sheetIn : C(Shell,ShellCone) := (includeCap shellOuter).comp (includeCap (seams inner))

theorem spin_sheet (h : H) (x : Shell) : spinCone h (sheetIn x) = sheetIn (sheet h x) := rfl

open CategoryTheory HomologicalComplex CapHomology Relative

abbrev spinDual (h : H) := (FundamentalPair.push (spinCone h)).dualMap

end Chiral.Pinch
