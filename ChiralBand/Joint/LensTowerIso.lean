module

public import ChiralBand.Joint.LensTowerPi

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

namespace LensTower
open Set Topology
noncomputable section

theorem uniqueThirdSubgroup (K : Subgroup G) (hk : Nat.card K = 3) : K = H := by
  refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [cardH, hk])
  intro g hg
  have h : (⟨g, hg⟩ : K) ^ Nat.card K = 1 := pow_card_eq_one'
  rw [hk] at h
  exact (mem_rootsOfUnity 3 g.val).mpr (congrArg (fun k : K => k.val.val) h)

def piL9Roots (x : L9) : FundamentalGroup L9 x ≃* G :=
  (piL9 x).trans MulOpposite.opMulEquiv.symm

section Lift
variable {E : Type*} [TopologicalSpace E] {p : E → L9}

/-- Covering spaces of this Hausdorff base are Hausdorff. -/
theorem coverHausdorff (hp : IsCoveringMap p) : T2Space E := by
  constructor
  intro a b h
  by_cases he : p a = p b
  · exact hp.isSeparatedMap a b he h
  · obtain ⟨U, V, hu, hv, ha, hb, hd⟩ := t2_separation he
    exact ⟨p ⁻¹' U, p ⁻¹' V, hu.preimage hp.continuous, hv.preimage hp.continuous,
      ha, hb, hd.preimage _⟩

theorem sphereLocallyPathConnected : LocallyPathConnectedSpace S3 := by
  let _ : Fact (Module.finrank ℝ V = 3 + 1) := ⟨dimV⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S3

/-- Deck transformations of S³ over L9 that preserve an intermediate lift. -/
def liftKernel (F : C(S3, E)) : Subgroup G where
  carrier := { g | ∀ x : S3, F (g • x) = F x }
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul, hg, hh]
  inv_mem' := by
    intro g hg x
    simpa using (hg (g⁻¹ • x)).symm

variable (hp : IsCoveringMap p) (F : C(S3, E)) (hF : p ∘ F = q9)
include hp hF

theorem liftKernelIff (g : G) (x : S3) :
    g ∈ liftKernel F ↔ F (g • x) = F x := by
  refine ⟨fun h => h x, fun h => ?_⟩
  have he : p ∘ (fun y => F (g • y)) = p ∘ F := by
    funext y
    exact (congrFun hF (g • y)).trans
      ((covering9.map_smul g).trans (congrFun hF y).symm)
  exact congrFun (hp.eq_of_comp_eq (F.continuous.comp (continuous_const_smul g))
    F.continuous he x h)

theorem liftSurj [ConnectedSpace E] : Function.Surjective F := by
  have := coverHausdorff hp
  have hl : IsLocalHomeomorph (p ∘ F) := hF.symm ▸ covering9.isCoveringMap.isLocalHomeomorph
  have hc : IsClopen (range F) :=
    ⟨(isCompact_range F.continuous).isClosed,
      (hl.of_comp hp.isLocalHomeomorph F.continuous).isOpenMap.isOpen_range⟩
  exact range_eq_univ.mp (hc.eq_univ (range_nonempty F))

theorem liftKernelCoset (x : S3) (g h : G) :
    (g : G ⧸ liftKernel F) = h ↔ F (g • x) = F (h • x) := by
  rw [QuotientGroup.eq_iff_div_mem, liftKernelIff hp F hF _ (h • x),
    ← mul_smul, div_mul_cancel]

/-- The intermediate fiber is the coset space by the subgroup of
deck transformations preserving the lift. -/
def liftFiberEquiv [ConnectedSpace E] (x : S3) :
    (G ⧸ liftKernel F) ≃ (p ⁻¹' {q9 x}) := by
  let f : G → (p ⁻¹' {q9 x}) :=
    fun g => ⟨F (g • x), (congrFun hF (g • x)).trans (covering9.map_smul g)⟩
  let f' : G ⧸ liftKernel F → (p ⁻¹' {q9 x}) :=
    Quotient.lift f (by
      intro g h e
      exact Subtype.ext ((liftKernelCoset hp F hF x g h).mp (Quotient.sound e)))
  refine Equiv.ofBijective f' ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective v
    exact (liftKernelCoset hp F hF x g h).mpr (congrArg Subtype.val huv)
  · intro e
    obtain ⟨y, hy⟩ := liftSurj hp F hF e.val
    have hxy : q9 y = q9 x :=
      (congrFun hF y).symm.trans ((congrArg p hy).trans e.prop)
    obtain ⟨g, rfl⟩ := covering9.apply_eq_iff_mem_orbit.mp hxy
    exact ⟨(g : G ⧸ liftKernel F), Subtype.ext hy⟩

theorem liftKernel_eq [ConnectedSpace E] (x : S3)
    (hd : Nat.card (p ⁻¹' {q9 x}) = 3) : liftKernel F = H := by
  have h := (liftKernel F).card_eq_card_quotient_mul_card_subgroup
  rw [cardG, Nat.card_congr (liftFiberEquiv hp F hF x), hd] at h
  apply uniqueThirdSubgroup
  omega

theorem liftEqIff (hK : liftKernel F = H) (x y : S3) :
    F x = F y ↔ q3 x = q3 y := by
  rw [covering3.apply_eq_iff_mem_orbit]
  constructor
  · intro e
    have hxy : q9 x = q9 y :=
      (congrFun hF x).symm.trans ((congrArg p e).trans (congrFun hF y))
    obtain ⟨g, rfl⟩ := covering9.apply_eq_iff_mem_orbit.mp hxy
    have hg := (liftKernelIff hp F hF g y).mpr e
    rw [hK] at hg
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact (liftKernelIff hp F hF g.val y).mp (hK.symm ▸ g.prop)

theorem liftDescends [ConnectedSpace E] (hK : liftKernel F = H) :
    ∃ e : L3 ≃ₜ E, e ∘ q3 = F ∧ p ∘ e = project := by
  have := coverHausdorff hp
  let f : L3 → E := Quotient.lift F (by
    intro x y h
    exact (liftEqIff hp F hF hK x y).mpr (Quotient.sound h))
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective a
      obtain ⟨y, rfl⟩ := covering3.toIsQuotientMap.surjective b
      exact (liftEqIff hp F hF hK x y).mp h
    · intro a
      obtain ⟨x, hx⟩ := liftSurj hp F hF a
      exact ⟨q3 x, hx⟩
  have hc : Continuous f := covering3.toIsQuotientMap.continuous_iff.mpr F.continuous
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc, rfl, ?_⟩
  funext a
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective a
  exact congrFun hF x

omit hF in
/-- Every connected three-sheeted covering of L(9,1) is the standard
L(3,1) covering. One chosen point of its fiber can be prescribed. It
suffices to measure the degree over the chosen basepoint. -/
theorem classifyTripleCoverBased [ConnectedSpace E] (x : S3) (a : E) (ha : p a = q9 x)
    (hd : Nat.card (p ⁻¹' {q9 x}) = 3) :
    ∃ e : L3 ≃ₜ E, e (q3 x) = a ∧ p ∘ e = project := by
  have := sphereLocallyPathConnected
  obtain ⟨f, ⟨hx, hf⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨q9, covering9.toIsQuotientMap.continuous⟩ x a ha
  obtain ⟨e, he, he'⟩ := liftDescends hp f hf (liftKernel_eq hp f hf x hd)
  exact ⟨e, (congrFun he x).trans hx, he'⟩

omit hF in
theorem classifyTripleCover [ConnectedSpace E] (hd : ∀ x : L9, Nat.card (p ⁻¹' {x}) = 3) :
    ∃ e : L3 ≃ₜ E, p ∘ e = project := by
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  obtain ⟨x, hx⟩ := covering9.toIsQuotientMap.surjective (p a)
  obtain ⟨e, _, he⟩ := classifyTripleCoverBased hp x a hx.symm (hd _)
  exact ⟨e, he⟩

end Lift
end
end LensTower
