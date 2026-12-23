-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugTransferIso

@[expose] public section

/-! A projective line avoiding all three deleted neighborhoods. -/
noncomputable section
namespace FreePlug.Surfaces
open LensTower

theorem three {u v w : ℂ} (h : u + v + w = 0)
    (s : ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 = 5) : ‖u‖ ^ 2 ≤ 10 / (3 : ℝ) := by
  have en : u = -(v+w) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc,h])
  have e : ‖u‖ ≤ ‖v‖ + ‖w‖ := by rw [en,norm_neg]; exact norm_add_le _ _
  have a := pow_le_pow_left₀ (norm_nonneg _) e 2
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

theorem line_bound (x : F) (h : ∑ i, x i = 0)
    (s : ∑ i, ‖x i‖ ^ 2 = 5) (i : Fin 3) : ‖x i‖ ^ 2 ≤ 10 / (3 : ℝ) := by
  rw [Fin.sum_univ_three] at h s
  fin_cases i
  · exact three h s
  · exact three (u := x 1) (v := x 0) (w := x 2) (by rw [add_comm _ (x 0)]; exact h) (by linarith)
  · exact three (u := x 2) (v := x 0) (w := x 1) (by rw [add_assoc,add_comm]; exact h) (by linarith)

def lineRep (x : F) (h : ∑ i, x i = 0) (s : ∑ i, ‖x i‖ ^ 2 = 5) : Frame :=
  ⟨x,(frame_iff x).mpr ⟨fun i => by nlinarith [line_bound x h s i],s⟩⟩

end FreePlug.Surfaces
