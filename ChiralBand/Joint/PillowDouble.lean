-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowSwap
public import ChiralBand.Joint.DoubleRestrict

@[expose] public section

/-!
# Regular parts of the two branched projections

The complements of the fixed points on the marked torus and of the fixed
arcs in the solid torus are path connected. In each product chart at least
one coordinate avoids its fixed set, so two coordinate paths suffice.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set MatchBoundary

theorem escape {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (P : X → Prop) (Q : Y → Prop)
    (a : X) (b : Y) (ha : ¬ P a) (hb : ¬ Q b) (U : Set (X × Y))
    (hu : ∀ s t, (s,t) ∈ U ↔ ¬ (P s ∧ Q t)) : PathConnectedSpace ↥U := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  have hor (x y : X) (z : Y) (hz : ¬ Q z) : JoinedIn U (x,z) (y,z) := by
    let p := PathConnectedSpace.somePath x y
    exact ⟨p.map (continuous_id.prodMk (continuous_const (y := z))),
      fun s => (hu (p s) z).mpr fun h => hz h.2⟩
  have ver (x : X) (hx : ¬ P x) (y z : Y) : JoinedIn U (x,y) (x,z) := by
    let p := PathConnectedSpace.somePath y z
    exact ⟨p.map ((continuous_const (y := x)).prodMk continuous_id),
      fun s => (hu x (p s)).mpr fun h => hx h.1⟩
  refine ⟨(a,b),(hu _ _).mpr (fun h => ha h.1),?_⟩
  rintro ⟨s,t⟩ h
  by_cases hp : P s
  · have hq : ¬ Q t := fun hq => (hu _ _).mp h ⟨hp,hq⟩
    exact (ver a ha b t).trans (hor a s t hq)
  · exact (hor a s b hb).trans (ver s hp b t)

def regularAngle : S1 := PiHandle.roundCircle.symm (angle 0 1 (by norm_num))

theorem regular_y : y (PiHandle.roundCircle regularAngle) = 1 := by
  rw [regularAngle,PiHandle.roundCircle.apply_symm_apply]
  rfl

theorem regular_bar : regularAngle ≠ bar regularAngle := by
  intro h
  have he := congrArg (fun z => y (PiHandle.roundCircle z)) h
  norm_num [regular_y] at he

theorem anglePaths : PathConnectedSpace S1 :=
  PiHandle.roundCircle.symm.surjective.pathConnectedSpace PiHandle.roundCircle.symm.continuous

theorem boundaryPaths : PathConnectedSpace ↥(boundary ⁻¹' branchᶜ) := by
  have := anglePaths
  apply escape (fun s => s = bar s) (fun t => t = bar t)
    regularAngle regularAngle regular_bar regular_bar
  intro s t
  change boundary (s,t) ∉ branch ↔ _
  rw [branched_rim]
  simp [reflect]

theorem regularPaths : PathConnectedSpace ↥(proj ⁻¹' branchᶜ) := by
  have := anglePaths
  have : PathConnectedSpace Disk := by
    have := contractDisk
    infer_instance
  let u : J := ⟨1,by norm_num,le_rfl⟩
  apply escape (fun d : Fin 1 × Disk => (square d.2).2.val = 0)
    (fun s => y (PiHandle.roundCircle s) = 0)
    (0,square.symm (u,u)) regularAngle
    (by rw [square.apply_symm_apply]; exact one_ne_zero) (by rw [regular_y]; exact one_ne_zero)
  intro d z
  exact not_congr (raw_branch (square d.2).2.val (PiHandle.roundCircle z))

theorem localPaths : LocallyPathConnectedSpace ↥(proj ⁻¹' branchᶜ) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1+1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact (branch_closed.isOpen_compl.preimage proj.continuous).locallyPathConnectedSpace

theorem single {w : Ball} (hw : w ∈ branch) {p q : Solid} (hp : proj p = w)
    (hq : proj q = w) : p = q := by
  rcases (proj_eq p q).mp (hp.trans hq.symm) with h|h
  · exact h
  · exact h.trans ((branch_iff q).mp (hq.symm ▸ hw)).symm

theorem double : Double proj branchᶜ := by
  refine ⟨onto,fun _ h _ _ => single (not_not.mp h),regular_cover.isCoveringMap_restrictPreimage,
    ?_,regularPaths,localPaths⟩
  intro b
  exact (Nat.card_congr (fibres proj branchᶜ b)).trans (regular_degree _ b.property)

end Pillow
