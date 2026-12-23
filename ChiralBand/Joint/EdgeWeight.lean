module

public import ChiralBand.Joint.LensTowerCyclic

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-! The cyclic character yields a weight on parametrized edges and
the weight sums agree on the two routes across a singular square. -/

noncomputable section
namespace EdgeWeight
open LensTower.Cyclic Path.Homotopic.Quotient
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
  {b : Y} (χ : FundamentalGroup Y b →* Deck) (f : C(X,Y))

def w (a : C(I,X)) : ZMod 3 :=
  (wt χ (mk (⟨f.comp a, rfl, rfl⟩ : Path (f (a 0)) (f (a 1))))).toAdd

theorem loop (a : C(I,X)) (h0 : f (a 0) = b) (h1 : f (a 1) = b) :
    w χ f a = (χ (.fromPath (mk (⟨f.comp a, h0, h1⟩ : Path b b)))).toAdd := by
  let p : Path b b := ⟨f.comp a, h0, h1⟩
  change (wt χ (mk (p.cast h0 h1))).toAdd = (χ (.fromPath (mk p))).toAdd
  rw [wt_cast, wt_loop]

theorem square (s : C(I × I,X)) :
    w χ f ⟨fun t => s (t,0),by fun_prop⟩ + w χ f ⟨fun t => s (1,t),by fun_prop⟩ =
    w χ f ⟨fun t => s (0,t),by fun_prop⟩ + w χ f ⟨fun t => s (t,1),by fun_prop⟩ := by
  let : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  let p : Path ((0,0) : I × I) (1,0) := ⟨⟨fun t => (t,0),by fun_prop⟩,rfl,rfl⟩
  let q : Path ((1,0) : I × I) (1,1) := ⟨⟨fun t => (1,t),by fun_prop⟩,rfl,rfl⟩
  let r : Path ((0,0) : I × I) (0,1) := ⟨⟨fun t => (0,t),by fun_prop⟩,rfl,rfl⟩
  let u : Path ((0,1) : I × I) (1,1) := ⟨⟨fun t => (t,1),by fun_prop⟩,rfl,rfl⟩
  let F := f.comp s
  have he := (SimplyConnectedSpace.paths_homotopic (p.trans q) (r.trans u)).map F
  have hh := congrArg (wt χ) (Path.Homotopic.Quotient.eq.mpr he)
  rw [Path.map_trans, Path.map_trans, mk_trans, mk_trans, wt_trans, wt_trans] at hh
  exact congrArg Multiplicative.toAdd hh

end EdgeWeight
