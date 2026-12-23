-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinSeam

@[expose] public section

noncomputable section
namespace Chiral.Join
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open scoped unitInterval

abbrev L := leftIn (seams inner) (seams face)
abbrev R := rightIn (seams inner) (seams face)
def span : C(Seams × I, Upper) := ⟨mid (seams inner) (seams face),mid_cont _ _⟩

def glue (s : Cn Seams 3) (a : Cn Shell 4) (b : Cn Plane 4) : Cn Upper 4 :=
  send L a + send R b + send span (collar s)

theorem glue_bounds (z : Cn L3 3) (s : Cn Seams 3) (hs : bd s = 0)
    (a : Cn Shell 4) (ha : bd a = send outer z - send (seams inner) s)
    (b : Cn Plane 4) (hb : bd b = send (seams face) s) :
    bd (glue s a b) = send rim z := by
  have h0 : span.comp (slice Seams 0) = L.comp (seams inner) :=
    ContinuousMap.ext fun _ => mid_zero _ _ _
  have h1 : span.comp (slice Seams 1) = R.comp (seams face) :=
    ContinuousMap.ext fun _ => mid_one _ _ _
  simp only [glue,bd_add,bd_send,ha,hb,bd_collar s hs,send_sub,send_comp,h0,h1,
    show L.comp outer = rim from rfl]
  abel

def lag : C(Seams × I,Seams × I) :=
  ⟨fun x => (x.1,delay x.2),continuous_fst.prodMk (delay.continuous.comp continuous_snd)⟩

theorem lag_closed (s : Cn Seams 3) (hs : bd s = 0) :
    bd (send lag (collar s) - collar s) = 0 := by
  have h0 : lag.comp (slice Seams 0) = slice Seams 0 := ContinuousMap.ext fun x =>
    Prod.ext rfl (by change delay 0 = 0; simp)
  have h1 : lag.comp (slice Seams 1) = slice Seams 1 := ContinuousMap.ext fun x =>
    Prod.ext rfl (by change delay 1 = 1; simp)
  rw [bd_sub,bd_send,bd_collar s hs,send_sub,send_comp,send_comp,h0,h1,sub_self]

end Chiral.Join
