-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DoubleRestrict

@[expose] public section

/-! Lift a homotopy along a branched double cover when every trajectory
stays in a single stratum. Uniqueness along the regular trajectories and
the singleton branch fibres ensure that different lifts never coalesce. -/
noncomputable section
namespace DetectBoundary
open Set Topology MatchBoundary
open scoped unitInterval

variable {X D Z : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Z]
  [CompactSpace X] [T2Space D] {U : Set D} {f : C(X,D)}

theorem continuous_branch (hu : IsOpen U) (hf : Double f U)
    (a : C(Z,D)) (l : Z → X) (hl : ∀ z, f (l z) = a z)
    (he : Continuous (fun z : ↥(a ⁻¹' U) => l z.val)) : Continuous l := by
  refine continuous_def.mpr fun V hv => ?_
  let S : Set ↥(a ⁻¹' U) := {z | l z.val ∈ V}
  have hs : IsOpen S := hv.preimage he
  have eq : l ⁻¹' V = Subtype.val '' S ∪ a ⁻¹' (f '' Vᶜ)ᶜ := by
    ext x
    constructor
    · intro h
      by_cases hx : a x ∈ U
      · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
      · right
        rintro ⟨y,hyV,hey⟩
        exact hyV ((hf.branch _ hx y _ hey (hl x)).symm ▸ (show l x ∈ V from h))
    · rintro (⟨z,hz,rfl⟩|h)
      · exact hz
      · by_contra hn
        exact h ⟨l x,hn,hl x⟩
  rw [eq]
  exact ((hu.preimage a.continuous).isOpenMap_subtypeVal S hs).union
    ((f.continuous.isClosedMap _ hv.isClosed_compl).isOpen_compl.preimage a.continuous)

theorem branched_lift (hu : IsOpen U) (hf : Double f U)
    (j : C(Z,X)) (a : C(Z × I,D)) (h0 : ∀ z, a (z,0) = f (j z))
    (reg : ∀ z t, a (z,t) ∈ U ↔ f (j z) ∈ U) :
    ∃ A : C(Z × I,X), (∀ p, f (A p) = a p) ∧ (∀ z, A (z,0) = j z) := by
  classical
  let V := (f.comp j) ⁻¹' U
  let J : C(↥V,↥(f ⁻¹' U)) := liftMark f U j (f.comp j) rfl
  let H : C(I × ↥V,↥U) := ⟨fun p => ⟨a (p.2.val,p.1),(reg _ _).mpr p.2.prop⟩,
    (a.continuous.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
      continuous_fst)).subtype_mk _⟩
  have h (z) : H (0,z) = cut f U (J z) := Subtype.ext (h0 z.val)
  let L := hf.sheets.liftHomotopy H J h
  let r : C(↥(a ⁻¹' U), I × ↥V) :=
    ⟨fun z => (z.val.2,⟨z.val.1,(reg _ _).mp z.prop⟩), by fun_prop⟩
  let l (z : Z × I) := if e : a z ∈ U then (L (r ⟨z,e⟩)).val else (hf.onto (a z)).choose
  have he (z : ↥(a ⁻¹' U)) : l z.val = (L (r z)).val := dite_eq_left z.prop
  have hl (z : Z × I) : f (l z) = a z := by
    unfold l
    split
    · rename_i e
      exact congrArg Subtype.val (congrFun (hf.sheets.liftHomotopy_lifts H J h) (r ⟨z,e⟩))
    · exact (hf.onto _).choose_spec
  have hc : Continuous l := continuous_branch hu hf a l hl (by
    simp_rw [he]
    exact continuous_subtypeVal.comp (L.continuous.comp r.continuous))
  refine ⟨⟨l,hc⟩,hl,fun z => ?_⟩
  change l (z,0) = j z
  by_cases hz : a (z,0) ∈ U
  · exact (he ⟨(z,0),hz⟩).trans (congrArg Subtype.val
      (hf.sheets.liftHomotopy_zero H J h ⟨z,(reg _ _).mp hz⟩))
  · exact hf.branch _ hz _ _ (hl _) (h0 z).symm

omit [CompactSpace X] [T2Space D] in
theorem separate_lifts (hf : Double f U) (p q : C(I,X))
    (h : ∀ t, f (p t) = f (q t)) (reg : ∀ t, f (p t) ∈ U ↔ f (p 0) ∈ U)
    (u : I) (hu : p u = q u) : p 0 = q 0 := by
  by_cases hp : f (p 0) ∈ U
  · let P : C(I, ↥(f ⁻¹' U)) :=
      ⟨fun t => ⟨p t,(reg t).mpr hp⟩,p.continuous.subtype_mk _⟩
    let Q : C(I, ↥(f ⁻¹' U)) :=
      ⟨fun t => ⟨q t,show f (q t) ∈ U by rw [← h]; exact (reg t).mpr hp⟩,
        q.continuous.subtype_mk _⟩
    exact congrArg Subtype.val (congrFun (hf.sheets.eq_of_comp_eq P.continuous Q.continuous
      (funext fun t => Subtype.ext (h t)) u (Subtype.ext hu)) 0)
  · exact hf.branch _ hp _ _ rfl (h 0).symm

end DetectBoundary
