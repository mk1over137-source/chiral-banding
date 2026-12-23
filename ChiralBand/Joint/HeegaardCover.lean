-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HeegaardCoordinates

@[expose] public section

/-! Removing a single angular leaf of the second affine chart
deletes just one point from the union of the two charts. -/
noncomputable section
namespace Heegaard
open LensTower DiskCaps Topology Metric Set NormedSpace
open scoped unitInterval

def pole := q9 (north 0)

def slit : Set L9 := Subtype.val '' {x : ↥(solid 1) | (chart 1 0 x).1 ≠ 1}

theorem slit_open : IsOpen slit :=
  (solid_open 1).isOpenMap_subtypeVal _ (isOpen_ne_fun (chart_cont 1 0).fst continuous_const)

theorem slit_sub : slit ⊆ solid 1 := by
  rintro _ ⟨x,_,rfl⟩
  exact x.prop

theorem mem_slit (x : ↥(solid 1)) : x.val ∈ slit ↔ (chart 1 0 x).1 ≠ 1 := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (Subtype.ext e : y = x) ▸ (show (chart 1 0 y).1 ≠ 1 from hy)
  · exact fun h => ⟨x,h,rfl⟩

theorem mem_first (x : ↥(solid 1)) : x.val ∈ solid 0 ↔ (chart 1 0 x).2 ≠ 0 := by
  rcases x with ⟨u,hu⟩
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective u
  change q9 y ∈ solid 0 ↔ _
  rw [mem_solid, chart_ratio]
  have hy := (mem_solid _ _).mp hu
  simp [hy]

theorem union_solid : solid 0 ∪ solid 1 = univ := by
  refine eq_univ_of_forall ?_
  intro u
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective u
  rw [mem_union,mem_solid,mem_solid]
  by_contra! h
  apply vne x
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

theorem pole_eq : pole = (sheet 1 (1,0)).val := by
  apply congrArg q9
  apply Subtype.ext
  change (north 0).val = (1 : ℂ) • (north 0).val
  rw [one_smul]

theorem chart_pole (x : ↥(solid 1)) : x.val = pole ↔ chart 1 0 x = (1,0) := by
  rw [pole_eq, ← Subtype.ext_iff, ← (chart_inj (by decide : (1 : Fin 2) ≠ 0)).eq_iff,
    chart_sheet (by decide : (1 : Fin 2) ≠ 0),one_pow]

theorem union_slit : solid 0 ∪ slit = {pole}ᶜ := by
  ext u
  by_cases hu : u ∈ solid 1
  · let x : ↥(solid 1) := ⟨u,hu⟩
    change (x.val ∈ solid 0 ∨ x.val ∈ slit) ↔ ¬x.val = pole
    rw [mem_first,mem_slit,chart_pole,Prod.ext_iff]
    tauto
  · have hm : u ∈ solid 0 := (show u ∈ solid 0 ∪ solid 1 by rw [union_solid]; trivial).resolve_right hu
    have hn : u ≠ pole := by
      intro e
      rw [e,pole_eq] at hu
      exact hu (sheet 1 (1,0)).prop
    exact iff_of_true (Or.inl hm) hn

end Heegaard
