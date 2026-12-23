-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientPrism

@[expose] public section

/-! A cap chain on the right, continued through one of the collars.
Its entire boundary now lies on the trace. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative DoubleCyl GlueCover
open scoped unitInterval

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : Fin 2 → C(L,W)) (g : C(L,A))

abbrev Joined := D (both f) (two g)
abbrev body := traceI (both f) (two g)
abbrev patch (i : Fin 2) := capI (both f) (two g) i

def bridge (i : Fin 2) : C(L × I, Joined f g) :=
  ⟨fun p => mid (both f) (two g) ((i,p.1),p.2),
    (mid_cont _ _).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩

theorem bridge_start (i : Fin 2) :
    (bridge f g i).comp (slice L 0) = (body f g).comp (f i) :=
  ContinuousMap.ext fun x => mid_zero (both f) (two g) (i,x)

theorem bridge_end (i : Fin 2) :
    (bridge f g i).comp (slice L 1) = (patch f g i).comp g :=
  ContinuousMap.ext fun x => mid_one (both f) (two g) (i,x)

def attached (i : Fin 2) (z : Cn L 3) (a : Cn A 4) : Cn (Joined f g) 4 :=
  send (patch f g i) a + send (bridge f g i) (collar z)

theorem bd_attached (i : Fin 2) (z : Cn L 3) (hz : bd z = 0)
    (a : Cn A 4) (ha : bd a = send g z) :
    bd (attached f g i z a) = send (body f g) (send (f i) z) := by
  rw [attached,bd_add,bd_send,ha,bd_send,bd_collar z hz,send_sub,
    send_comp,send_comp,send_comp,bridge_start,bridge_end,send_comp]
  abel

def radial : C(L × I, Cone g) :=
  ⟨fun p => mid (pt L) g (p.1,delay p.2),
    (mid_cont _ _).comp (continuous_fst.prodMk (delay.continuous.comp continuous_snd))⟩

def sector (z : Cn L 3) (a : Cn A 4) : Cn (Cone g) 4 :=
  send (includeCap g) a + send (radial g) (collar z) -
    (send (ContinuousMap.const A (vertex g)) a +
      send (ContinuousMap.const (L × I) (vertex g)) (collar z))

theorem bd_sector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    bd (sector g z a) = 0 := by
  have h₀ : (radial g).comp (slice L 0) = ContinuousMap.const L (vertex g) := by
    apply ContinuousMap.ext
    intro x
    change mid (pt L) g (x,delay 0) = vertex g
    rw [delay_zero,mid_zero]; rfl
  have h₁ : (radial g).comp (slice L 1) = (includeCap g).comp g := by
    apply ContinuousMap.ext
    intro x
    change mid (pt L) g (x,delay 1) = _
    rw [delay_one,mid_one]; rfl
  simp only [sector,bd_sub,bd_add,bd_send,ha,bd_collar z hz,send_sub,send_comp,h₀,h₁]
  change _ + (send (ContinuousMap.const L (vertex g)) z - _) -
    (send (ContinuousMap.const L (vertex g)) z +
      (send (ContinuousMap.const L (vertex g)) z - send (ContinuousMap.const L (vertex g)) z)) = 0
  abel

def closedSector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    H4 (Cone g) := class4 (sector g z a) (bd_sector g z hz a ha)

end Chiral.Orient
