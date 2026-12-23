-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapGlued

@[expose] public section

noncomputable section
namespace Chiral.Cap
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

abbrev Model := EuclideanSpace ℝ (Fin 4)
@[instance_reducible] def liftCharts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model Y] {f : X → Y} (hf : IsLocalHomeomorph f) : ChartedSpace Model X :=
  letI : ChartedSpace Y X := {
    atlas := Set.univ
    chartAt := fun x => (hf.localInverseAt x).symm
    mem_chart_source := fun _ => hf.self_mem_localInverseAt_target
    chart_mem_atlas := fun _ => Set.mem_univ _ }
  ChartedSpace.comp Model Y X

end Chiral.Cap
