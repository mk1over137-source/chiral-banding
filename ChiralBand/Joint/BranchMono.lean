-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BranchFiber
public import ChiralBand.Joint.BranchFamily

@[expose] public section

/-! Injectivity in top degree for the actual fixed branched projection.
The finite family calculation occurs upstairs. Only the unbranched
ninth-root quotient uses covering transfer. -/
noncomputable section
namespace Chiral.Branch
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand LensTower Relative Orient
open CapHomology hiding Deck
open Topology Set
open TorusChart

theorem sphere_detector {O : Set S3} (hO : IsOpen O) (ho : O.Nonempty) :
    ∃ (c : C(S3,Space)) (a : Space), Mono (homologyMap (inc c) 3) ∧
      ∀ x ∉ closure O, c x = a := by
  let e := chart exactAdjust
  let f : C(S3,Space) := ⟨e.symm,e.symm.continuous⟩
  obtain ⟨c,hm,hc⟩ := local_detector (hO.preimage e.continuous) (ho.preimage e.surjective)
  refine ⟨c.comp f,(↑(0:ChiralBand.E3) : Space),?_,fun x hx => hc _ ?_⟩
  · have : IsIso (homologyMap (inc f) 3) := (homologyIso e.symm.toHomotopyEquiv 3).isIso_hom
    have he : homologyMap (inc (c.comp f)) 3 =
        homologyMap (inc f) 3 ≫ homologyMap (inc c) 3 := by
      unfold inc
      rw [← homologyMap_comp,← singular.map_comp]
      rfl
    rw [he]
    infer_instance
  · change e (e.symm x) ∉ O
    rw [e.apply_symm_apply]
    exact fun h => hx (subset_closure h)

theorem multiple_mono {A B : CapHomology.V} (t : A ⟶ B) (h : Mono t) (n : ℕ) (hn : n ≠ 0) :
    Mono (n • t) := by
  constructor
  intro Z f g he
  rw [Preadditive.comp_nsmul,Preadditive.comp_nsmul,← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at he
  have z : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  exact (cancel_mono t).mp (smul_right_injective _ z he)

theorem upstairs_mono : Mono (homologyMap (inc upstairs) 3) := by
  let := Fintype.ofFinite Index
  obtain ⟨O,hO,ho,uniq⟩ := separated_zone move pole ordinary
  obtain ⟨c,v,hm,hc⟩ := sphere_detector hO ⟨pole,ho⟩
  obtain ⟨q,hq⟩ := localized_degree move upstairs c v (closure O) fiber hc
    upstairs_quotient isClosed_closure uniq move_path
  have : Mono (homologyMap (inc upstairs) 3 ≫ homologyMap (inc q) 3) := by
    rw [hq]
    exact multiple_mono _ hm _ Fintype.card_ne_zero
  exact mono_of_mono _ (homologyMap (inc q) 3)

theorem projection_mono : Mono (homologyMap (inc Orient.projection) 3) := by
  let p := homologyMap (inc quotient) 3
  let q := homologyMap (inc Orient.projection) 3
  have hm : Mono (p ≫ q) := by
    unfold p q inc
    rw [← homologyMap_comp,← singular.map_comp]
    exact upstairs_mono
  have : Epi p := descent covering9
  have : Mono p := mono_of_mono p q
  have := isIso_of_mono_of_epi p
  have e : q = inv p ≫ (p ≫ q) := (IsIso.inv_hom_id_assoc p q).symm
  change Mono q
  rw [e]
  infer_instance

end Chiral.Branch
