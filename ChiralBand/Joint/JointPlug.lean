-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointPlane
public import ChiralBand.Joint.JointHandle
public import ChiralBand.Joint.JointRim
public import ChiralBand.Joint.LinkManifold

@[expose] public section

/-! Charts of the closed manifold from charts of the cap (`assemble`). -/
noncomputable section
namespace Chiral.Joint
open Topology Set DoubleCyl LensTower FreePlug GlueCover Cap
open scoped unitInterval

def innerSleeve : Sleeve (seams inner) :=
  ⟨innerCollar,innerCollar_closed.injective,innerCollar_zero,innerCollar_open⟩

def ShellCharts : Prop :=
  ∀ x : Shell, 0 < height x → height x < 1 → HasChart x

theorem upperChart
    (hf : Sleeve (seams face)) (hs : ShellCharts)
    (x : Upper) (hx : x ∈ away rim) : HasChart x := by
  obtain ⟨c⟩ := sphereCharts
  obtain ⟨p⟩ := copyCharts 3 S3
  let : ChartedSpace Model3 Seams := p
  refine pieces innerSleeve hf (fun y => y ∈ away rim) ?_ (fun p hp _ => planeChart p hp) x hx
  intro p hp h
  have hz : height p ≠ 0 := by
    intro e
    obtain ⟨i,y,he⟩ := (mem_inner_iff p).mpr e
    exact hp ⟨(i,y),he⟩
  have ho : height p ≠ 1 := by
    intro e
    obtain ⟨z,rfl⟩ := (mem_outer_iff p).mpr e
    exact h ⟨z,rfl⟩
  exact hs p (lt_of_le_of_ne unitInterval.nonneg' hz.symm)
    (lt_of_le_of_ne unitInterval.le_one' ho)

theorem lowerChart
    (hf : Sleeve (seams face)) (hs : ShellCharts)
    (x : Lower) (hx : x ∈ away lowRim) : HasChart x := by
  obtain ⟨p,rfl⟩ := (quotCover inner_map face_map).toIsQuotientMap.surjective x
  apply chart_down FreePlug.covering.isLocalHomeomorph (w := p)
  apply upperChart hf hs
  rintro ⟨l,rfl⟩
  exact hx ⟨lens l,capComm l⟩

def doubled {L A : Type} [TopologicalSpace L] [TopologicalSpace A] {f : C(L,A)}
    (c : Sleeve f) : Sleeve (two f) where
  map := ⟨fun z => (z.1.1,c.map (z.1.2,z.2)),by fun_prop⟩
  injective := by
    rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
    obtain ⟨rfl,u⟩ := Prod.mk.inj (show (i,c.map (x,s)) = (j,c.map (y,t)) from e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (c.injective u)
    rfl
  zero := fun x => Prod.ext rfl (c.zero x.2)
  opened := by
    convert c.opened.preimage (continuous_snd (X := Fin 2)) using 1
    ext p
    constructor
    · rintro ⟨⟨i,x⟩,t,ht,rfl⟩
      exact ⟨x,t,ht,rfl⟩
    · rintro ⟨x,t,ht,e⟩
      exact ⟨(p.1,x),t,ht,Prod.ext rfl e⟩

theorem assemble
    (cap : ∀ x ∈ away lowRim, HasChart x) : Links.ManifoldStep := by
  intro R
  obtain ⟨h⟩ := lens9Charts
  obtain ⟨l⟩ := copyCharts 2 L9
  have := traceHaus R
  have := lowerHaus
  obtain ⟨c⟩ := traceSleeve R.surgery
  apply charts_of_local
  intro p
  refine pieces c (doubled lowerSleeve) (fun _ => True)
    (fun w hw _ => traceChart R.surgery w hw) ?_ p trivial
  rintro ⟨i,x⟩ hx _
  exact chart_down (slice_open i).isLocalHomeomorph
    (cap x (by rintro ⟨l,rfl⟩; exact hx ⟨(i,l),rfl⟩))

end Chiral.Joint
