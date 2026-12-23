module

public import ChiralBand.Statement

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open ChiralBand
open Topology Filter Set

namespace SphereBand

/-- Compact time makes the control at infinity uniform for the whole family. -/
theorem extend_family {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace X] [T2Space X] (F : T → X ≃ₜ X)
    (hf : Continuous (fun p : T × X => F p.1 p.2))
    (hg : Continuous (fun p : T × X => (F p.1).symm p.2)) :
    Continuous (fun p : T × OnePoint X => (F p.1).onePointCongr p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  induction x using OnePoint.rec with
  | coe x =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, prod_map_right, tendsto_map'_iff,
      ← nhds_prod_eq]
    exact (OnePoint.continuous_coe.comp hf).continuousAt
  | infty =>
    change _ ≤ 𝓝 (OnePoint.infty : OnePoint X)
    rw [OnePoint.le_nhds_infty]
    intro s _ hs
    let L := (fun p : T × X => (F p.1).symm p.2) '' (univ ×ˢ s)
    have hL : IsCompact L := (isCompact_univ.prod hs).image hg
    have hU := OnePoint.hasBasis_nhds_infty.mem_of_mem (i := L) ⟨hL.isClosed, hL⟩
    rw [mem_map]
    apply mem_of_superset (continuousAt_snd.preimage_mem_nhds hU)
    rintro ⟨t',x'⟩ hx
    change x' ∈ (↑) '' Lᶜ ∪ {(OnePoint.infty : OnePoint X)} at hx
    rcases hx with ⟨z,hz,rfl⟩ | (rfl : x' = _)
    · refine Or.inl ⟨F t' z, ?_, rfl⟩
      intro h
      exact hz ⟨(t',F t' z), ⟨trivial,h⟩, (F t').symm_apply_apply z⟩
    · exact Or.inr rfl

abbrev Space := OnePoint E3
def toSphere : Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [E3])

def includeSet (A : Set E3) : Set Space := (↑) '' A

theorem extend_isotopy {A B : Set E3} (h : AmbientIsotopic A B) :
    ∃ f : Space ≃ₜ Space, f '' includeSet A = includeSet B ∧
      f OnePoint.infty = OnePoint.infty ∧
      ContinuousMap.Homotopic (ContinuousMap.id Space) ⟨f, f.continuous⟩ := by
  obtain ⟨F,hf,hg,h0,rfl⟩ := h
  refine ⟨(F 1).onePointCongr, ?_, rfl, ⟨⟨⟨_, extend_family F hf hg⟩, ?_, ?_⟩⟩⟩
  · rw [includeSet, includeSet, Set.image_image, Set.image_image]
    rfl
  · intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => change (↑(F 0 x) : Space) = ↑x; rw [h0]
  · intro x; rfl

def flipZ (p : E3) : E3 := !₂[p 0, p 1, -p 2]

theorem flipZ_invol : Function.Involutive flipZ := by
  intro p
  ext i
  fin_cases i <;> simp [flipZ]

def mirror : E3 ≃ₜ E3 where
  toFun := flipZ
  invFun := flipZ
  left_inv := flipZ_invol
  right_inv := flipZ_invol
  continuous_toFun := by unfold flipZ; fun_prop
  continuous_invFun := by unfold flipZ; fun_prop

theorem reflected (n : ℤ) : mirror.onePointCongr '' includeSet (torusKnot n) =
    includeSet (torusKnot (-n)) := by
  unfold includeSet torusKnot
  rw [image_image, ← range_comp, ← range_comp]
  congr 1
  funext t
  change (↑(flipZ (torusKnotPoint n t)) : Space) = ↑(torusKnotPoint (-n) t)
  simp [flipZ, torusKnotPoint, neg_mul]

end SphereBand
