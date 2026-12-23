-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneStrip

@[expose] public section

noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

def c : ℝ := Real.sqrt (5/2)
theorem cp : 0 < c := by unfold c; positivity

theorem c_norm (u : Circle) : ‖c • (u : ℂ)‖ = c := by
  rw [norm_smul,Real.norm_of_nonneg cp.le,u.norm_coe,mul_one]

def embed : C(Circle,Strip) where
  toFun u := ⟨(0,c • (u : ℂ)),by
    have hc : c ^ 2 = 5/2 := Real.sq_sqrt (by norm_num)
    have h : 1 ≤ c := by nlinarith [cp]
    norm_num [Bag,u.norm_coe,abs_of_pos cp,hc,h]⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

theorem arg_embed (u : Circle) : arg (embed u) = u := by
  apply Subtype.ext
  change (c • (u : ℂ)) / ↑‖c • (u : ℂ)‖ = (u : ℂ)
  rw [c_norm,Complex.real_smul,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr cp.ne')]

theorem slide_zero (x : Strip) : slide 0 x = (embed (arg x)).val := by
  change slide 0 x = (0,c • (arg x : ℂ))
  simp [slide,lengthSq,c]

def stripEquiv : ContinuousMap.HomotopyEquiv Strip Circle where
  toFun := arg
  invFun := embed
  left_inv := ⟨{
    toFun := fun z => ⟨slide z.1 z.2,slide_membership z.1 z.2⟩
    continuous_toFun := slide_cont.subtype_mk _
    map_zero_left := fun x => Subtype.ext (slide_zero x)
    map_one_left := fun x => Subtype.ext (slide_one x) }⟩
  right_inv := by
    rw [show arg.comp embed = ContinuousMap.id Circle from ContinuousMap.ext arg_embed]

end PlanePatch
