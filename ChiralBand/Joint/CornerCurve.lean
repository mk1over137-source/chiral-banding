-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CornerData

@[expose] public section

noncomputable section
namespace Chiral.SmoothData
open ChiralBand BandCharts Filter Set Topology
open scoped ContDiff

variable (R : SmoothData) {j s : ℝ}

theorem cutCurve (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    ∃ f : C(ℝ,ℝ × ℝ), f s = (j,0) ∧
      (∀ x, |(f x).1 - j| < 1/4) ∧
      ∀ᶠ t in 𝓝 s, R.e ((t,(f t).1),(f t).2) ∈ R.K := by
  obtain ⟨g,h,hh⟩ := R.corner hs hj
  have hn : ∀ᶠ x in 𝓝 s, |(g x).1 - j| < 1/4 :=
    (hh.self_of_nhds.1.fst.sub_const j).abs.eventually
      (gt_mem_nhds (by norm_num [h]))
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hh.and hn)
  let k (t : ℝ) := min (s+δ) (max (s-δ) t)
  have hk : Continuous k := by unfold k; fun_prop
  have hb (t : ℝ) : k t ∈ Metric.closedBall s δ := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    unfold k
    exact ⟨by linarith [le_min (show s-δ ≤ s+δ by linarith) (le_max_left (s-δ) t)],
      by linarith [min_le_left (s+δ) (max (s-δ) t)]⟩
  have he : k =ᶠ[𝓝 s] id := by
    filter_upwards [Icc_mem_nhds (show s - δ < s by linarith) (show s < s+δ by linarith)]
      with t ht
    exact (congrArg (min (s+δ)) (max_eq_right ht.1)).trans (min_eq_right ht.2)
  refine ⟨⟨g ∘ k,continuous_iff_continuousAt.mpr fun t ↦
      (hδ (hb t)).1.1.comp hk.continuousAt⟩,
    (congrArg g he.self_of_nhds).trans h,fun x ↦ (hδ (hb x)).2,?_⟩
  filter_upwards [he,hh] with t ht hht
  change R.e ((t,(g (k t)).1),(g (k t)).2) ∈ R.K
  rw [ht]
  exact hht.2

theorem extended (hj : j ∈ EdgeY) :
    ∃ f : C(ℝ,ℝ × ℝ), (∀ x ∈ Icc (0:ℝ) 1, f x = (j,0)) ∧
      (∀ x, |(f x).1 - j| < 1/2) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ t in 𝓝 s, R.e ((t,(f t).1),(f t).2) ∈ R.K := by
  obtain ⟨a,ha,da,h₀⟩ := R.cutCurve (left_mem_Icc.mpr zero_le_one) hj
  obtain ⟨b,hb,db,h₁⟩ := R.cutCurve (right_mem_Icc.mpr zero_le_one) hj
  let f : C(ℝ,ℝ × ℝ) :=
    ⟨fun t ↦ a (min 0 t) + b (max 1 t) - (j,0),by fun_prop⟩
  have hl (x : ℝ) (hx : x ≤ 0) : f x = a x := by
    simp [f,min_eq_right hx,max_eq_left (hx.trans zero_le_one),hb]
  have hr (x : ℝ) (hx : 1 ≤ x) : f x = b x := by
    simp [f,max_eq_right hx,min_eq_left (zero_le_one.trans hx),ha]
  have hm (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f x = (j,0) := by
    simp [f,min_eq_left hx.1,max_eq_left hx.2,ha,hb]
  refine ⟨f,hm,fun x ↦ ?_,fun s hs ↦ ?_⟩
  · change |(a (min 0 x)).1 + (b (max 1 x)).1 - j - j| < _
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp (da (min 0 x))).1,(abs_lt.mp (da (min 0 x))).2,
      (abs_lt.mp (db (max 1 x))).1,(abs_lt.mp (db (max 1 x))).2]
  · have l : ∀ᶠ x in 𝓝 s, x ≤ 0 → R.e ((x,(a x).1),(a x).2) ∈ R.K := by
      rcases hs.1.eq_or_lt with e|e
      · subst s; exact h₀.mono fun _ h _ ↦ h
      · exact (lt_mem_nhds e).mono fun _ h h' ↦ (not_lt.mpr h' h).elim
    have r : ∀ᶠ x in 𝓝 s, 1 ≤ x → R.e ((x,(b x).1),(b x).2) ∈ R.K := by
      rcases hs.2.eq_or_lt with e|e
      · subst s; exact h₁.mono fun _ h _ ↦ h
      · exact (gt_mem_nhds e).mono fun _ h h' ↦ (not_lt.mpr h' h).elim
    filter_upwards [l,r] with x hx hy
    rcases le_total x 0 with h|h
    · rw [hl x h]; exact hx h
    rcases le_total 1 x with t|t
    · rw [hr x t]; exact hy t
    rw [hm x ⟨h,t⟩]
    exact (R.edge_eq ⟨h,t⟩ hj).symm ▸ edge_mem R.band ⟨⟨h,t⟩,hj⟩

end Chiral.SmoothData
