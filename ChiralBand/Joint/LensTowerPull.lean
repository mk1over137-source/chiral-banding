module

public import ChiralBand.Joint.LensTowerIso

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

namespace LensTower
open Set Topology
noncomputable section

variable {B W E : Type*} [TopologicalSpace B] [TopologicalSpace W] [TopologicalSpace E]

abbrev Pull (i : C(B, W)) (p : E → W) := {z : B × E // i z.1 = p z.2}

namespace Pull

def proj (i : C(B, W)) (p : E → W) : Pull i p → B := fun z => z.val.1

theorem proj_continuous (i : C(B, W)) (p : E → W) : Continuous (proj i p) :=
  continuous_fst.comp continuous_subtypeVal

def fiberEquiv (i : C(B, W)) (p : E → W) (b : B) :
    (proj i p ⁻¹' {b}) ≃ (p ⁻¹' {i b}) where
  toFun z := ⟨z.val.val.2, z.val.prop.symm.trans (congrArg i z.prop)⟩
  invFun e := ⟨⟨(b, e.val), e.prop.symm⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.prop.symm rfl))
  right_inv _ := rfl

theorem covering (i : C(B, W)) {p : E → W} (hp : IsCoveringMap p) :
    IsCoveringMap (proj i p) := by
  intro b
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := p ⁻¹' {i b})
  obtain ⟨hd, U, hx, hu, _, f, hf⟩ := hp (i b)
  let D := i ⁻¹' U
  let A := proj i p ⁻¹' D
  let e : A → p ⁻¹' U := fun z =>
    ⟨z.val.val.2, by rw [mem_preimage, ← z.val.prop]; exact z.prop⟩
  let j : D → U := fun z => ⟨i z.val, z.prop⟩
  let k : D × (p ⁻¹' {i b}) → p ⁻¹' U := fun w => f.symm (j w.1, w.2)
  have hk (w) : p (k w).val = i w.1.val := by
    rw [← hf]
    simp [k, j]
  have he : Continuous e :=
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have hj : Continuous j := (i.continuous.comp continuous_subtypeVal).subtype_mk _
  have hc : Continuous k :=
    f.symm.continuous.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  refine ⟨hd, D, hx, hu.preimage i.continuous,
    (hu.preimage i.continuous).preimage (proj_continuous i p),
      { toFun := fun z => (⟨z.val.val.1, z.prop⟩, (f (e z)).2)
        invFun := fun w => ⟨⟨(w.1.val, (k w).val), (hk w).symm⟩, w.1.prop⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro z
    have hw : j ⟨z.val.val.1, z.prop⟩ = (f (e z)).1 :=
      Subtype.ext (z.val.prop.trans (hf (e z)).symm)
    apply Subtype.ext
    refine Subtype.ext (Prod.ext rfl ?_)
    change (f.symm (j ⟨z.val.val.1, z.prop⟩, (f (e z)).2)).val = (e z).val
    rw [hw, Prod.mk.eta, f.symm_apply_apply]
  · intro w
    refine Prod.ext rfl ?_
    change (f (f.symm (j w.1, w.2))).2 = w.2
    rw [f.apply_symm_apply]
  · exact (((proj_continuous i p).comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp (f.continuous.comp he))
  · exact (((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp hc)).subtype_mk _).subtype_mk _

open Path.Homotopic.Quotient

/-- Surjectivity on loops lets us choose a path between specified points
mapping to any given path class with the correct endpoints. -/
theorem pathClassSurjective [PathConnectedSpace B] (i : C(B, W)) (b : B)
    (hi : Function.Surjective (FundamentalGroup.map i b)) (a : B)
    (δ : Path.Homotopic.Quotient (i b) (i a)) :
    ∃ γ : Path b a, (mk γ).map i = δ := by
  let c := PathConnectedSpace.somePath b a
  obtain ⟨α, hα⟩ := hi (.fromPath (δ.trans ((mk c).map i).symm))
  obtain ⟨r, hr⟩ := mk_surjective α.toPath
  refine ⟨r.trans c, ?_⟩
  replace hα : α.toPath.map i = δ.trans ((mk c).map i).symm := congrArg FundamentalGroup.toPath hα
  rw [← mk_map, Path.map_trans, mk_trans, mk_map, mk_map, hr, hα, trans_assoc, symm_trans,
    trans_refl]

theorem joined [PathConnectedSpace B] [PathConnectedSpace E] (i : C(B, W))
    {p : E → W} (hp : IsCoveringMap p) (z w : Pull i p)
    (hi : Function.Surjective (FundamentalGroup.map i z.val.1)) : Joined z w := by
  let d := PathConnectedSpace.somePath z.val.2 w.val.2
  let δ := (mk d).map ⟨p, hp.continuous⟩
  obtain ⟨γ, hγ⟩ :=
    pathClassSurjective i z.val.1 hi w.val.1 (δ.cast z.prop w.prop)
  let a : p ⁻¹' {i z.val.1} := ⟨z.val.2, z.prop.symm⟩
  let b : p ⁻¹' {i w.val.1} := ⟨w.val.2, w.prop.symm⟩
  have hmono : hp.monodromy ((mk γ).map i) a = b := by
    apply hp.monodromy_eq_of_map_eq (mk d)
    rw [hγ]
    change δ = (δ.cast z.prop w.prop).cast z.prop.symm w.prop.symm
    rw [Path.Homotopic.Quotient.cast_cast]
    exact (cast_rfl_rfl δ).symm
  let c : C(unitInterval, W) := (γ.map i.continuous).toContinuousMap
  let hc : c 0 = p z.val.2 := (γ.map i.continuous).source.trans z.prop
  let f := hp.liftPath c z.val.2 hc
  have h1 : f 1 = w.val.2 := congrArg Subtype.val hmono
  have h0 : f 0 = z.val.2 := hp.liftPath_zero ..
  have hf (t) : i (γ t) = p (f t) := (congrFun (hp.liftPath_lifts c z.val.2 hc) t).symm
  exact ⟨{ toFun := fun t => ⟨(γ t, f t), hf t⟩
           continuous_toFun := (γ.continuous.prodMk f.continuous).subtype_mk _
           source' := Subtype.ext (Prod.ext γ.source h0)
           target' := Subtype.ext (Prod.ext γ.target h1) }⟩

theorem pathConnected [PathConnectedSpace B] [PathConnectedSpace E] (i : C(B, W))
    {p : E → W} (hp : IsCoveringMap p) (b : B)
    (hi : Function.Surjective (FundamentalGroup.map i b))
    (he : Nonempty (p ⁻¹' {i b})) : PathConnectedSpace (Pull i p) := by
  obtain ⟨a⟩ := he
  let z : Pull i p := ⟨(b, a.val), a.prop.symm⟩
  have h (w : Pull i p) := joined i hp z w hi
  exact ⟨⟨z⟩, fun x y => (h x).symm.trans (h y)⟩

/-- A connected degree-three covering of a trace restricts to the standard
covering on a lens space whose inclusion surjects on fundamental groups. -/
theorem lensRestriction [PathConnectedSpace E] (i : C(L9, W))
    {p : E → W} (hp : IsCoveringMap p) (hd : ∀ w, Nat.card (p ⁻¹' {w}) = 3)
    (b : L9) (hi : Function.Surjective (FundamentalGroup.map i b)) :
    ∃ e : L3 ≃ₜ Pull i p, proj i p ∘ e = project := by
  have he : Nonempty (p ⁻¹' {i b}) := by
    exact (Nat.card_pos_iff.mp (by rw [hd]; decide : 0 < Nat.card (p ⁻¹' {i b}))).1
  have := pathConnected i hp b hi he
  exact classifyTripleCover (covering i hp)
    (fun x => (Nat.card_congr (fiberEquiv i p x)).trans (hd _))

end Pull
end
end LensTower
