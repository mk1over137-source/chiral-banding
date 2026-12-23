-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HeegaardHomology
public import ChiralBand.Joint.PunctureMove

@[expose] public section

/-! Transfer of the puncture comparison from the coordinate pole to
an arbitrary point by a homeomorphism of the diagonal lens space. -/
noncomputable section
namespace Heegaard
open LensTower Set
open CategoryTheory HomologicalComplex ModHom ModHom.OpenCover

def punctureEquiv {p q : L9} (e : L9 ≃ₜ L9) (h : e p = q) :
    ↥({p}ᶜ : Set L9) ≃ₜ ↥({q}ᶜ : Set L9) :=
  e.subtype (fun x => by
    change x ≠ p ↔ e x ≠ q
    rw [← h,Ne,Ne,e.injective.eq_iff])

theorem mono (h : Mono (homologyMap (comparison (solid 0) (solid 1)) 2)) (p : L9) :
    Mono (homologyMap (singular.map (into ({p}ᶜ : Set L9))) 2) := by
  obtain ⟨e,he⟩ := Puncture.transitive p pole
  let f := punctureEquiv e he
  let u : TopCat.of L9 ⟶ TopCat.of L9 := TopCat.ofHom ⟨e,e.continuous⟩
  let v := TopCat.ofHom f.toHomotopyEquiv.toFun
  have nat : into ({p}ᶜ : Set L9) ≫ u = v ≫ into ({pole}ᶜ : Set L9) := rfl
  have : IsIso (homologyMap (singular.map v) 2) := (homologyIso f.toHomotopyEquiv 2).isIso_hom
  have hv : Mono (homologyMap (singular.map v) 2) := inferInstance
  refine @mono_of_mono _ _ _ _ _ _ (homologyMap (singular.map u) 2) ?_
  rw [← homologyMap_comp,← singular.map_comp,nat,singular.map_comp,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ hv _ (mono_pole h)

end Heegaard
