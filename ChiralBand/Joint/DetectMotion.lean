-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectConnected
public import ChiralBand.Joint.DetectMove
public import ChiralBand.Joint.DetectFlow

@[expose] public section

/-! The marked rim detects characters of the actual regular exterior.
No separate tube, collar or connectivity data for the outside arcs
are required. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand Set Topology MatchBoundary DetectBoundary
open CapHomology (S1)

theorem exterior_motion (R : SmoothData) :
    Moves R.regular ((Subtype.val : R.exterior → Space) ⁻¹' R.ball) := by
  obtain ⟨A,ha,ha',H,h0,reg,h⟩ := R.flow _ _ (R.mid_in false) (R.mid_in true) R.mid_ne
  exact R.move_from_flow A ha ha' H h0 reg h

theorem detect_auto (R : SmoothData)
    (paths : PathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    (localPaths : LocallyPathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    {j : C(S1 × S1, ↥(R.left ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut R.left R.exterior).comp j = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular)) :
    Detects (cut m R.regular) o := by
  let := R.exterior_contractible
  let := R.exterior_locally
  let := R.openRegular.locallyPathConnectedSpace
  have charts := charts_of_retract R.openRegular (puncture R.center) R.radial R.sec R.retract
  have hf := restrictDouble R.left _ R.before _ _ R.regularLeft paths localPaths
  obtain ⟨V,hv,cover,r,H⟩ := R.exterior_motion.homotopy m (R.rim_marked F hF m h)
  exact of_filling _ _ F hF R.before.2.1 _ R.openRegular hf m h hz o charts V hv cover r H

end Chiral.SmoothData

namespace DetectBoundary
open Chiral SphereBand Set Topology MatchBoundary CapHomology
open LensTower (L9)
open scoped LensTower

theorem paths_auto (R : SmoothData) (p : C(L9,Space)) (A : Set Space)
    (hp : IsDouble A p) (reg : ∀ b : R.exterior, b ∈ R.regular ↔ b.val ∉ A)
    {j : C(S1 × S1, ↥(p ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (i : C(S1 × S1, ↥(p ⁻¹' R.exterior))) (hi : range i = range j)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut p R.exterior).comp i = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular)) :
    PathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) ∧
    LocallyPathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) :=
  paths_of_homotopy R p A hp reg F hF i hi m h hz o (R.exterior_motion.homotopy m)

end DetectBoundary
