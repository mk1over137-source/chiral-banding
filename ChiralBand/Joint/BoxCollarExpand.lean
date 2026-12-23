-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExactExterior

@[expose] public section

/-!
# A rectangular collar with four straight trajectories

Enlarge the first interval by t at each end. The transverse y-coordinate
expands only outside [0,1]. This fixes both attaching heights. The normal
coordinate scales by 1+t. A continuous level function records the unique
expanded boundary through each point outside the original interior.
-/
noncomputable section
namespace BoxCollar
open BandCharts Set Topology

def dx (t x : ℝ) := (1+2*t)*x-t
def dy (t y : ℝ) := y + t * (min y 0 + max (y-1) 0)
def dz (t z : ℝ) := (1+t)*z

def expand (t : ℝ) (p : A) : A := ((dx t p.1.1,dy t p.1.2),dz t p.2)

theorem continuous_expand : Continuous (fun z : A × ℝ => expand z.2 z.1) := by
  unfold expand dx dy dz
  fun_prop

@[simp] theorem expand_zero (p : A) : expand 0 p = p := by simp [expand,dx,dy,dz]

theorem strict_x {t : ℝ} (ht : 0 ≤ t) : StrictMono (dx t) := by
  intro x y h
  unfold dx
  linarith [mul_lt_mul_of_pos_left h (show (0:ℝ) < 1+2*t by positivity)]
theorem strict_y {t : ℝ} (ht : 0 ≤ t) : StrictMono (dy t) := by
  intro x y h
  exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
    (add_le_add (min_le_min h.le le_rfl) (max_le_max (by linarith) le_rfl)) ht)

theorem strict_z {t : ℝ} (ht : 0 ≤ t) : StrictMono (dz t) :=
  fun _ _ h => mul_lt_mul_of_pos_left h (by positivity)

theorem extent {t : ℝ} (ht : 0 ≤ t) (p : A) :
    (expand t p).1.2 ∈ ({0,1} : Set ℝ) ∧ (expand t p).2 = 0 ↔
      p.1.2 ∈ ({0,1} : Set ℝ) ∧ p.2 = 0 := by
  have e0 (y : ℝ) : dy t y = 0 ↔ y = 0 :=
    (show dy t y = 0 ↔ dy t y = dy t 0 by simp [dy]).trans (strict_y ht).injective.eq_iff
  have e1 (y : ℝ) : dy t y = 1 ↔ y = 1 :=
    (show dy t y = 1 ↔ dy t y = dy t 1 by simp [dy]).trans (strict_y ht).injective.eq_iff
  have ez (z : ℝ) : dz t z = 0 ↔ z = 0 :=
    (show dz t z = 0 ↔ dz t z = dz t 0 by simp [dz]).trans (strict_z ht).injective.eq_iff
  simp only [expand,mem_insert_iff,mem_singleton_iff,e0,e1,ez]

theorem inj {t : ℝ} (ht : 0 ≤ t) : Function.Injective (expand t) := by
  intro p q h
  simp only [expand,Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext ((strict_x ht).injective h.1.1)
    ((strict_y ht).injective h.1.2)) ((strict_z ht).injective h.2)

variable {a t : ℝ}

theorem low_y (ha : 0 < a) (t : ℝ) : dy t (-a) = -(1+t)*a := by
  rw [dy,min_eq_left (by linarith),max_eq_right (by linarith)]
  ring

theorem high_y (ha : 0 < a) (t : ℝ) : dy t (1+a) = 1+(1+t)*a := by
  rw [dy,min_eq_right (by linarith),max_eq_left (by linarith)]
  ring

def level (a : ℝ) (p : A) : ℝ :=
  max (max (-p.1.1) (p.1.1-1))
    (max (max ((-p.1.2)/a-1) ((p.1.2-1)/a-1)) (|p.2|/a-1))

theorem continuous_level (a : ℝ) : Continuous (level a) := by unfold level; fun_prop

theorem level_le (ha : 0 < a) (p : A) (t : ℝ) :
    level a p ≤ t ↔
      (p.1.1 ∈ Icc (dx t 0) (dx t 1) ∧ p.1.2 ∈ Icc (dy t (-a)) (dy t (1+a))) ∧
        p.2 ∈ Icc (dz t (-a)) (dz t a) := by
  simp only [level,max_le_iff,mem_Icc,low_y ha,high_y ha,dx,dz,sub_le_iff_le_add,
    div_le_iff₀ ha,abs_le]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,⟨h₅,h₆⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩

theorem level_lt (ha : 0 < a) (p : A) (t : ℝ) :
    level a p < t ↔
      (p.1.1 ∈ Ioo (dx t 0) (dx t 1) ∧ p.1.2 ∈ Ioo (dy t (-a)) (dy t (1+a))) ∧
        p.2 ∈ Ioo (dz t (-a)) (dz t a) := by
  simp only [level,max_lt_iff,mem_Ioo,low_y ha,high_y ha,dx,dz,sub_lt_iff_lt_add,
    div_lt_iff₀ ha,abs_lt]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,⟨h₅,h₆⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩

theorem expand_le (ha : 0 < a) (ht : 0 ≤ t) (p : A) :
    level a (expand t p) ≤ t ↔ p ∈ box a := by
  simp only [level_le ha,expand,mem_Icc,(strict_x ht).le_iff_le,
    (strict_y ht).le_iff_le,(strict_z ht).le_iff_le,box,mem_prod]

theorem expand_lt (ha : 0 < a) (ht : 0 ≤ t) (p : A) :
    level a (expand t p) < t ↔ p ∈ interior (box a) := by
  simp only [level_lt ha,expand,mem_Ioo,(strict_x ht).lt_iff_lt,
    (strict_y ht).lt_iff_lt,(strict_z ht).lt_iff_lt,box,mem_prod,interior_prod_eq,interior_Icc]

theorem compact (a : ℝ) : IsCompact (box a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

theorem closed (a : ℝ) : IsClosed (box a) := (compact a).isClosed

theorem exterior (ha : 0 < a) (p : A) : p ∉ interior (box a) ↔ 0 ≤ level a p := by
  simpa using (not_congr (expand_lt ha le_rfl p)).symm

theorem level_eq (ha : 0 < a) (ht : 0 ≤ t) (p : A) :
    level a (expand t p) = t ↔ p ∈ frontier (box a) := by
  rw [(closed _).frontier_eq,mem_sdiff,← expand_le ha ht,← expand_lt ha ht,not_lt,le_antisymm_iff]

theorem onto (ha : 0 < a) (p : A) (hp : 0 ≤ level a p) :
    ∃ z ∈ frontier (box a), expand (level a p) z = p := by
  let t := level a p
  obtain ⟨⟨hx,hy⟩,hz⟩ := (level_le ha p t).mp le_rfl
  have cx : Continuous (dx t) := by unfold dx; fun_prop
  have cy : Continuous (dy t) := by unfold dy; fun_prop
  have cz : Continuous (dz t) := by unfold dz; fun_prop
  obtain ⟨x,_,ex⟩ := intermediate_value_Icc zero_le_one cx.continuousOn hx
  obtain ⟨y,_,ey⟩ := intermediate_value_Icc (show -a ≤ 1+a by linarith) cy.continuousOn hy
  obtain ⟨z,_,ez⟩ := intermediate_value_Icc (show -a ≤ a by linarith) cz.continuousOn hz
  have he : expand t ((x,y),z) = p := Prod.ext (Prod.ext ex ey) ez
  exact ⟨_,(level_eq ha hp _).mp (congrArg (level a) he),he⟩

theorem thickness {S : Set A} (ho : IsOpen S) (hs : box a ⊆ S) :
    ∃ δ > (0:ℝ), ∀ p ∈ box a, ∀ t ∈ Icc 0 δ, expand t p ∈ S := by
  have sub : box a ×ˢ ({0} : Set ℝ) ⊆ (fun z : A × ℝ => expand z.2 z.1) ⁻¹' S := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = 0 at ht
    subst t
    exact show expand 0 p ∈ S by rw [expand_zero]; exact hs hp
  obtain ⟨u,v,_,hv,hcu,hv₀,huv⟩ := generalized_tube_lemma (compact a) isCompact_singleton
    (ho.preimage continuous_expand) sub
  obtain ⟨r,hr,hrv⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv₀ (mem_singleton 0)))
  refine ⟨r/2,half_pos hr,fun p hp t ht => ?_⟩
  have hm : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  exact huv (show (p,t) ∈ u ×ˢ v from ⟨hcu hp,hrv hm⟩)

end BoxCollar
