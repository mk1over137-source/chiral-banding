-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.VanColumns
public import ChiralBand.Joint.HopfPLine

@[expose] public section

/-! A map to the projective line on the entire compact shell.
Both coordinate descriptions are valid across their common open set. -/
noncomputable section
namespace FreePlug.Van
open LensTower
open scoped ComplexConjugate unitInterval
open Detect Chiral.Pinch Chiral.Pinch.Hopf

open Classical in
def image (p : Shell) : ↥Proj.line :=
  if h : (u p,diff p) ≠ (0 : ℂ × ℂ) then point (u p) (diff p) h
  else point (quad p) (second p) ((cover p).resolve_left h)

theorem image_first (p : Shell) (h : (u p,diff p) ≠ (0 : ℂ × ℂ)) :
    image p = point (u p) (diff p) h := by rw [image,dite_eq_left h]

theorem image_last (p : Shell) (h : (quad p,second p) ≠ (0 : ℂ × ℂ)) :
    image p = point (quad p) (second p) h := by
  unfold image
  split_ifs
  · exact point_eq_iff.mpr (compatible p)
  · rfl

theorem near {x y : Shell → ℂ} (hx : Continuous x) (hy : Continuous y)
    (e : ∀ p, ∀ h : (x p,y p) ≠ (0 : ℂ × ℂ), image p = point (x p) (y p) h)
    (p : Shell) (h : (x p,y p) ≠ (0 : ℂ × ℂ)) : ContinuousAt image p := by
  let s : Set Shell := {t | (x t,y t) ≠ (0 : ℂ × ℂ)}
  have op : IsOpen s := isOpen_ne_fun (hx.prodMk hy) continuous_const
  have hc : ContinuousOn image s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have a : Continuous (fun t : ↥s => x t.val) := hx.comp continuous_subtypeVal
    have b : Continuous (fun t : ↥s => y t.val) := hy.comp continuous_subtypeVal
    exact (point_cont a b (fun t => t.prop)).congr (fun t => (e _ t.prop).symm)
  exact hc.continuousAt (op.mem_nhds h)

def ruling : C(Shell,↥Proj.line) :=
  ⟨image,continuous_iff_continuousAt.mpr (fun p => (cover p).elim
    (near (by unfold u; fun_prop) diff_cont image_first p)
    (near quad_cont second_cont image_last p))⟩

end FreePlug.Van
