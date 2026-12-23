-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ProjHomology
public import ChiralBand.Joint.ShellMono

@[expose] public section

/-! Homogeneous coordinates on the actual projective line. -/
noncomputable section
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj

def vec (x y : ℂ) : F := ![x,y,-(x+y)]

def mag (x y : ℂ) := ∑ i, ‖vec x y i‖ ^ 2

theorem mag_pos {x y : ℂ} (h : (x,y) ≠ (0 : ℂ × ℂ)) : 0 < mag x y := by
  rw [mag,Fin.sum_univ_three]
  change 0 < ‖x‖^2 + ‖y‖^2 + ‖vec x y 2‖^2
  by_cases e : x = 0
  · have b := norm_pos_iff.mpr (show y ≠ 0 from fun k => h (Prod.ext e k))
    positivity
  · have b := norm_pos_iff.mpr e
    positivity

def size (x y : ℂ) := Real.sqrt (5 / mag x y)

def frame (x y : ℂ) (h : (x,y) ≠ (0 : ℂ × ℂ)) : Frame :=
  lineRep ((size x y : ℂ) • vec x y) (by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    simp [vec,Fin.sum_univ_three]) (by
      have e : size x y ^ 2 = 5 / mag x y :=
        Real.sq_sqrt (div_pos (by norm_num) (mag_pos h)).le
      simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,
        Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ size x y from Real.sqrt_nonneg _),e]
      exact div_mul_cancel₀ _ (mag_pos h).ne')

def point (x y : ℂ) (h : (x,y) ≠ (0 : ℂ × ℂ)) : ↥line :=
  ⟨q (frame x y h),(mem_line _).mpr (by
    change ∑ i, (size x y : ℂ) * vec x y i = 0
    simp only [← Finset.mul_sum]
    simp [vec,Fin.sum_univ_three])⟩

theorem point_cont {X : Type} [TopologicalSpace X] {x y : X → ℂ}
    (hx : Continuous x) (hy : Continuous y) (h : ∀ t, (x t,y t) ≠ (0 : ℂ × ℂ)) :
    Continuous (fun t => point (x t) (y t) (h t)) := by
  have c : Continuous (fun t => vec (x t) (y t)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [vec] <;> fun_prop
  have m : Continuous (fun t => mag (x t) (y t)) := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply _).comp c).norm).pow _
  have s : Continuous (fun t => size (x t) (y t)) :=
    Real.continuous_sqrt.comp (continuous_const.div m fun t => (mag_pos (h t)).ne')
  exact (FreePlug.quotient.continuous.comp
    (((Complex.continuous_ofReal.comp s).smul c).subtype_mk _)).subtype_mk _

theorem unit_ne (u : S3) : (u.val 0,u.val 1) ≠ (0 : ℂ × ℂ) := by
  intro e
  exact (Detect.unitIn u).prop (A2.veq (congrArg Prod.fst e) (congrArg Prod.snd e))

def hopf : C(S3,↥line) :=
  ⟨fun x => point (x.val 0) (x.val 1) (unit_ne x),
    point_cont (by fun_prop) (by fun_prop) unit_ne⟩

theorem vec_ne {x y : ℂ} (h : (x,y) ≠ (0 : ℂ × ℂ)) : vec x y ≠ 0 := by
  intro e
  exact h (Prod.ext (congrFun e 0) (congrFun e 1))

theorem stripped (x y : ℂ) (h : (x,y) ≠ (0 : ℂ × ℂ)) :
    planeIn (point x y h).val = project ⟨vec x y,vec_ne h⟩ :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ (frame_ne_zero (frame x y h))
    (vec_ne h)).mpr ⟨(size x y : ℂ),rfl⟩

theorem point_eq_iff {x y z w : ℂ} {h : (x,y) ≠ (0 : ℂ × ℂ)} {k : (z,w) ≠ (0 : ℂ × ℂ)} :
    point x y h = point z w k ↔ x*w = z*y := by
  rw [Subtype.ext_iff,← planeIn_injective.eq_iff,stripped,stripped]
  change Projectivization.mk ℂ (vec x y) (vec_ne h) =
    Projectivization.mk ℂ (vec z w) (vec_ne k) ↔ _
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c,hc⟩
    have a : c*z = x := congrFun hc 0
    have b : c*w = y := congrFun hc 1
    rw [← a,← b]; ring
  intro e
  obtain ⟨c,a,b⟩ : ∃ c : ℂ, c*z = x ∧ c*w = y := by
    by_cases hz : z = 0
    · have hw : w ≠ 0 := fun h0 => k (Prod.ext hz h0)
      refine ⟨y/w,?_,div_mul_cancel₀ _ hw⟩
      rw [hz,mul_zero]
      rw [hz,zero_mul] at e
      exact ((mul_eq_zero.mp e).resolve_right hw).symm
    refine ⟨x/z,div_mul_cancel₀ _ hz,?_⟩
    rw [div_mul_eq_mul_div,e,mul_comm z, mul_div_cancel_right₀ _ hz]
  refine ⟨c,?_⟩
  funext i
  fin_cases i <;> simp [vec,mul_add,a,b]

end Chiral.Pinch.Hopf
