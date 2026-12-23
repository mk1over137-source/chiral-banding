module

public import ChiralBand.Joint.LensBranchCover

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open LensTower Metric Topology Set
open scoped ComplexConjugate
namespace LensBranch.Local
open LensBranch

def difference (x : S3) := left (raised x)^9 - right (raised x)^9

def signed : L9 → ℂ := Quotient.lift difference (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  have hr : radius (g • y) = radius y := by
    change (weight (raw ((g.val : ℂ) • y.val)))⁻¹ ^ _ = _
    rw [raw_mul]
    rfl
  have he : raised (g • y) = (g.val : ℂ) • raised y := by
    rw [raised,raised,hr,smul_comm]
    rfl
  simp only [difference,he,left_mul,right_mul,mul_pow,← map_pow,root_pow,map_one,one_mul])

lemma signed_exchange (x : S3) : signed (q9 (exchange x)) = - signed (q9 x) := by
  change difference _ = -difference _
  simp [difference,raised_exchange]

lemma continuous_signed : Continuous signed := by
  apply covering9.toIsQuotientMap.continuous_iff.mpr
  change Continuous difference
  have hc : Continuous raised := (Complex.continuous_ofReal.comp continuous_radius).smul
    continuous_subtypeVal
  have h₀ : Continuous left := by unfold left; fun_prop
  have h₁ : Continuous right := by unfold right; fun_prop
  exact ((h₀.comp hc).pow 9).sub ((h₁.comp hc).pow 9)

def disc (w : Base) := w.val.1^2 - 4*w.val.2^9
abbrev Graph := {v : Base × ℂ // v.2^2 = disc v.1}

lemma signed_sq (z : L9) : signed z ^ 2 = disc (branchMap z) := by
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  change difference x ^ 2 = (raw (raised x)).1^2 - 4*(raw (raised x)).2^9
  simp only [difference, raw, mul_pow]
  ring

def graphMap (z : L9) : Graph := ⟨(branchMap z,signed z),signed_sq z⟩

lemma graph_bij : Function.Bijective graphMap := by
  constructor
  · intro a b h
    obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective b
    have ha : a ∈ branchMap ⁻¹' {onSphere x} := congrArg (fun z : Graph => z.val.1) h
    have hs : signed a = signed (q9 x) := congrArg (fun z : Graph => z.val.2) h
    rw [branch_fiber] at ha
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with h'|h'
    · exact h'
    rw [h',signed_exchange] at hs
    have hz : signed (q9 x) = 0 := by linear_combination -hs/2
    have he := signed_sq (q9 x)
    rw [hz,zero_pow (by decide : 2 ≠ 0),branchMap_q9,disc] at he
    exact h'.trans ((branch_iff x).mp (sub_eq_zero.mp he.symm)).symm
  · rintro ⟨⟨w,d⟩,hd⟩
    obtain ⟨z,rfl⟩ := branchMap_surjective w
    obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
    have he : d^2 = signed (q9 x)^2 := hd.trans (signed_sq _).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨q9 x,Subtype.ext (Prod.ext rfl he.symm)⟩
    · exact ⟨q9 (exchange x),Subtype.ext (Prod.ext (onSphere_exchange x)
        ((signed_exchange x).trans he.symm))⟩

def graphHomeo : L9 ≃ₜ Graph :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective graphMap graph_bij)
    ((continuous_branchMap.prodMk continuous_signed).subtype_mk _)

abbrev Unit := {z : ℂ // ‖z‖ = 1}
abbrev Model := Unit × ℂ

def angle (z : ℂ) : Unit :=
  if h : z = 0 then ⟨1,norm_one⟩ else
    ⟨z / (‖z‖ : ℂ),by rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]⟩

lemma angle_val {z : ℂ} (hz : z ≠ 0) : (angle z).val = z / (‖z‖ : ℂ) := by
  rw [angle,dite_eq_right hz]

lemma angle_cont : ContinuousOn angle {z | z ≠ 0} := by
  apply (Topology.IsInducing.subtypeVal (t := {z : ℂ | ‖z‖ = 1})).continuousOn_iff.mpr
  exact (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    (fun _ h => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).congr
    (fun _ h => angle_val h)

def chart (w : Base) : Model := (angle w.val.1, 1 - 4*w.val.2^9 / w.val.1^2)
def length (t : ℂ) : ℝ := Real.sqrt (1 / (1+‖1-t‖))
def first (z : Model) := z.1.val * (length z.2 : ℂ)
def ninth (z : Model) := (1-z.2)*first z^2/4

lemma length_pos (t : ℂ) : 0 < length t := by unfold length; positivity

lemma first_norm (z : Model) : ‖first z‖ = length z.2 := by
  rw [first,norm_mul,z.1.prop,Complex.norm_of_nonneg (length_pos _).le,one_mul]

lemma first_ne (z : Model) : first z ≠ 0 :=
  norm_ne_zero_iff.mp ((first_norm z).trans_ne (length_pos _).ne')

lemma first_chart {w : Base} (hs : w.val.1 ≠ 0) : first (chart w) = w.val.1 := by
  have hw : ‖w.val.1‖^2 + 4*‖w.val.2‖^9 = 1 := w.prop
  have hn := norm_ne_zero_iff.mpr hs
  have he : length (chart w).2 = ‖w.val.1‖ := by
    apply (sq_eq_sq₀ (length_pos _).le (norm_nonneg _)).mp
    rw [length,Real.sq_sqrt (by positivity)]
    simp only [chart,sub_sub_cancel,norm_div,norm_mul,norm_pow]
    norm_num
    field_simp
    linarith
  rw [first,he]
  change (angle w.val.1).val * _ = _
  rw [angle_val hs,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)]

lemma ninth_chart {w : Base} (hs : w.val.1 ≠ 0) : ninth (chart w) = w.val.2^9 := by
  rw [ninth,first_chart hs]
  simp only [chart,sub_sub_cancel]
  field_simp

lemma first_angle (z : Model) : angle (first z) = z.1 := by
  apply Subtype.ext
  rw [angle_val (first_ne _),first_norm,first,mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr (length_pos _).ne')]

lemma recover_weight (z : Model) {p : ℂ} (hp : p^9 = ninth z) :
    weight (first z,p) = 1 := by
  have h := congrArg norm hp
  simp only [ninth,norm_div,norm_mul,norm_pow] at h
  norm_num at h
  change ‖first z‖^2 + 4*‖p‖^9 = 1
  rw [h, first_norm, length, Real.sq_sqrt (by positivity)]
  have ht : 0 < 1 + ‖1-z.2‖ := by positivity
  field_simp

lemma continuous_first : Continuous first := by unfold first length; fun_prop (disch := intros; positivity)
lemma continuous_ninth : Continuous ninth := by
  have hc := continuous_first
  unfold ninth
  fun_prop

lemma root_chart {p : ℂ} (hp : p ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = (fun z => z^9) ∧ p ∈ e.source := by
  have hd := (hasStrictDerivAt_pow 9 p).hasStrictFDerivAt_equiv
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hp))
  exact ⟨hd.toOpenPartialHomeomorph _, rfl, hd.mem_toOpenPartialHomeomorph_source⟩

variable (e : OpenPartialHomeomorph ℂ ℂ)

def source : Set Base := {w | w.val.1 ≠ 0 ∧ w.val.2 ∈ e.source}
def target : Set Model := ninth ⁻¹' e.target

def recover (z : Model) : Base :=
  if h : weight (first z,e.symm (ninth z)) = 1 then ⟨_,h⟩ else knotPoint 0

lemma recover_val {z : Model} (hz : z ∈ target e) (he' : (e : ℂ → ℂ) = fun z => z^9) :
    (recover e z).val = (first z,e.symm (ninth z)) := by
  have h : e.symm (ninth z) ^ 9 = ninth z := by
    have h' := e.right_inv hz
    rw [he'] at h'
    exact h'
  rw [recover,dite_eq_left (recover_weight z h)]

def baseChart (he' : (e : ℂ → ℂ) = fun z => z^9) : OpenPartialHomeomorph Base Model where
  toFun := chart
  invFun := recover e
  source := source e
  target := target e
  map_source' := by
    intro w hw
    change ninth (chart w) ∈ e.target
    rw [ninth_chart hw.1]
    have h := e.map_source hw.2
    rwa [he'] at h
  map_target' := by
    intro z hz
    change (recover e z).val.1 ≠ 0 ∧ (recover e z).val.2 ∈ e.source
    rw [recover_val e hz he']
    exact ⟨first_ne _,e.map_target hz⟩
  left_inv' := by
    intro w hw
    have hh : e w.val.2 = ninth (chart w) := by rw [ninth_chart hw.1,he']
    have hz : chart w ∈ target e := by
      change ninth (chart w) ∈ e.target
      rw [←hh]
      exact e.map_source hw.2
    apply Subtype.ext
    rw [recover_val e hz he',first_chart hw.1,← hh,e.left_inv hw.2]
  right_inv' := by
    intro z hz
    have h : e.symm (ninth z) ^ 9 = ninth z := by
      have h' := e.right_inv hz
      rw [he'] at h'
      exact h'
    rw [chart,recover_val e hz he']
    simp only [first_angle,h]
    refine Prod.ext rfl ?_
    dsimp only [ninth]
    have := first_ne z
    field_simp
    ring
  continuousOn_toFun := by
    have h₁ : Continuous (fun w : Base => w.val.1) := continuous_subtypeVal.fst
    have h₂ : Continuous (fun w : Base => w.val.2) := continuous_subtypeVal.snd
    exact (angle_cont.comp h₁.continuousOn (s := source e) (fun _ h => h.1)).prodMk
      (continuousOn_const.sub ((continuousOn_const.mul (h₂.pow 9).continuousOn).div
        (h₁.pow 2).continuousOn (fun _ h => pow_ne_zero _ h.1)))
  continuousOn_invFun := by
    apply (Topology.IsInducing.subtypeVal (t := {w : W | weight w = 1})).continuousOn_iff.mpr
    exact (continuous_first.continuousOn.prodMk (e.continuousOn_symm.comp
      continuous_ninth.continuousOn (fun _ h => h))).congr
      (fun _ h => recover_val e h he')
  open_source := (isOpen_ne_fun continuous_subtypeVal.fst continuous_const).inter
    (e.open_source.preimage continuous_subtypeVal.snd)
  open_target := e.open_target.preimage continuous_ninth

def sq (z : Model) : Model := (z.1,z.2^2)
lemma sq_cont : Continuous sq := by unfold sq; fun_prop

def upstairs (x : Graph) : Model :=
  (angle x.val.1.val.1, x.val.2 / x.val.1.val.1)

lemma disc_chart {w : Base} (hs : w.val.1 ≠ 0) : disc w = (chart w).2 * w.val.1^2 := by
  simp only [disc,chart]
  field_simp

lemma sq_upstairs {x : Graph} (hs : x.val.1.val.1 ≠ 0) :
    sq (upstairs x) = chart x.val.1 := by
  refine Prod.ext rfl ?_
  change (x.val.2/x.val.1.val.1)^2 = _
  rw [div_pow,x.prop,disc_chart hs,mul_div_cancel_right₀ _ (pow_ne_zero _ hs)]

def assemble (w : Base) (t : ℂ) : Graph :=
  if h : t^2 = disc w then ⟨(w,t),h⟩ else graphMap (Classical.arbitrary L9)

def unchart (z : Model) : Graph :=
  assemble (recover e (sq z)) (z.2 * (recover e (sq z)).val.1)

variable (he : (e : ℂ → ℂ) = fun z => z^9)

include he in
lemma unchart_val {z : Model} (hz : sq z ∈ target e) :
    (unchart e z).val = (recover e (sq z),z.2*(recover e (sq z)).val.1) := by
  have hm : recover e (sq z) ∈ source e := (baseChart e he).map_target hz
  have hi : chart (recover e (sq z)) = sq z := (baseChart e he).right_inv hz
  have ht : (z.2*(recover e (sq z)).val.1)^2 = disc (recover e (sq z)) := by
    rw [mul_pow,disc_chart hm.1,hi]
    rfl
  rw [unchart,assemble,dite_eq_left ht]

def graphChart (he' : (e : ℂ → ℂ) = fun z => z^9) : OpenPartialHomeomorph Graph Model where
  toFun := upstairs
  invFun := unchart e
  source := {x | x.val.1 ∈ source e}
  target := sq ⁻¹' target e
  map_source' := by
    intro x hx
    change x.val.1 ∈ source e at hx
    change sq (upstairs x) ∈ target e
    rw [sq_upstairs hx.1]
    exact (baseChart e he').map_source hx
  map_target' := by
    intro z hz
    change (unchart e z).val.1 ∈ source e
    rw [unchart_val e he' hz]
    exact (baseChart e he').map_target hz
  left_inv' := by
    intro x hx
    change x.val.1 ∈ source e at hx
    have hz : sq (upstairs x) ∈ target e := by
      rw [sq_upstairs hx.1]
      exact (baseChart e he').map_source hx
    have hi : recover e (chart x.val.1) = x.val.1 := (baseChart e he').left_inv hx
    apply Subtype.ext
    rw [unchart_val e he' hz,sq_upstairs hx.1,hi]
    simp only [upstairs,div_mul_cancel₀ _ hx.1]
  right_inv' := by
    intro z hz
    have hm : recover e (sq z) ∈ source e := (baseChart e he').map_target hz
    have hi : chart (recover e (sq z)) = sq z := (baseChart e he').right_inv hz
    rw [upstairs,unchart_val e he' hz]
    have hi' := congrArg Prod.fst hi
    refine Prod.ext hi' ?_
    exact mul_div_cancel_right₀ _ hm.1
  continuousOn_toFun := by
    have h₁ : Continuous (fun x : Graph => x.val.1.val.1) :=
      continuous_subtypeVal.fst.subtypeVal.fst
    have h₂ : Continuous (fun x : Graph => x.val.2) := continuous_subtypeVal.snd
    exact (angle_cont.comp h₁.continuousOn (s := {x : Graph | x.val.1 ∈ source e})
      (fun _ h => h.1)).prodMk
      (h₂.continuousOn.div h₁.continuousOn (fun _ h => h.1))
  continuousOn_invFun := by
    have hc : ContinuousOn (recover e ∘ sq) (sq ⁻¹' target e) :=
      (baseChart e he').continuousOn_symm.comp sq_cont.continuousOn (fun _ h => h)
    apply (Topology.IsInducing.subtypeVal (t := {v : Base × ℂ | v.2^2 = disc v.1})).continuousOn_iff.mpr
    exact (hc.prodMk (continuous_snd.continuousOn.mul
      (continuous_subtypeVal.fst.comp_continuousOn hc))).congr
      (fun _ h => unchart_val e he' h)
  open_source := (baseChart e he').open_source.preimage continuous_subtypeVal.fst
  open_target := (baseChart e he').open_target.preimage sq_cont

lemma chart_branch {w : Base} (hs : w.val.1 ≠ 0) : w ∈ branch ↔ (chart w).2 = 0 := by
  change w.val.1^2 = 4*w.val.2^9 ↔ _
  rw [← sub_eq_zero]
  change disc w = 0 ↔ _
  rw [disc_chart hs,mul_eq_zero]
  exact or_iff_left (pow_ne_zero _ hs)

/-- Local normal form of the lens projection over every branch point.
Both chart domains correspond exactly under projection, with the upstairs
coordinate squaring onto the transverse disk coordinate downstairs. -/
theorem local_model (w : Base) (hw : w ∈ branch) :
    ∃ (a : OpenPartialHomeomorph Base Model) (b : OpenPartialHomeomorph L9 Model),
      w ∈ a.source ∧
      b.source = branchMap ⁻¹' a.source ∧
      b.target = sq ⁻¹' a.target ∧
      (∀ x ∈ b.source, sq (b x) = a (branchMap x)) ∧
      (∀ v ∈ a.source, v ∈ branch ↔ (a v).2 = 0) := by
  have hs : w.val.1 ≠ 0 := norm_ne_zero_iff.mp
    ((branch_norm hw).1.trans_ne c_pos.ne')
  have hp : w.val.2 ≠ 0 := by
    intro h
    change w.val.1^2 = 4*w.val.2^9 at hw
    rw [h,zero_pow (by decide : 9 ≠ 0),mul_zero] at hw
    exact pow_ne_zero 2 hs hw
  obtain ⟨r,hr,hp'⟩ := root_chart hp
  refine ⟨baseChart r hr,graphHomeo.transOpenPartialHomeomorph (graphChart r hr),
    ⟨hs,hp'⟩,rfl,rfl,?_,?_⟩
  · intro x hx
    change branchMap x ∈ source r at hx
    exact sq_upstairs (x := graphHomeo x) hx.1
  · intro v hv
    exact chart_branch hv.1

def unitCircle : Unit ≃ₜ Circle where
  toFun z := ⟨z.val,mem_sphere_zero_iff_norm.mpr z.prop⟩
  invFun z := ⟨z.val,Circle.norm_coe z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

lemma angle_line (z : Unit) : ∃ e : OpenPartialHomeomorph Unit ℝ, z ∈ e.source := by
  obtain ⟨t,ht⟩ := Circle.exp_surjective (unitCircle z)
  obtain ⟨e,he,he'⟩ := isLocalHomeomorph_circleExp t
  refine ⟨unitCircle.transOpenPartialHomeomorph e.symm,?_⟩
  change unitCircle z ∈ e.target
  rw [← ht]
  exact (show e t = Circle.exp t by rw [he']) ▸ e.map_source he

def squareTransverse (z : ℝ × ℂ) := (z.1,z.2^2)

/-- An exact neighborhood model for a simple double branch in real dimension three. -/
def LocalSquare {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (A : Set Y) (w : Y) : Prop :=
  ∃ (a : OpenPartialHomeomorph Y (ℝ × ℂ)) (b : OpenPartialHomeomorph X (ℝ × ℂ)),
    w ∈ a.source ∧ b.source = f ⁻¹' a.source ∧
    b.target = squareTransverse ⁻¹' a.target ∧
    (∀ x ∈ b.source, squareTransverse (b x) = a (f x)) ∧
    (∀ v ∈ a.source, v ∈ A ↔ (a v).2 = 0)

theorem real_model (w : Base) (hw : w ∈ branch) : LocalSquare branchMap branch w := by
  obtain ⟨a,b,hw',hs,ht,hx,hv⟩ := local_model w hw
  obtain ⟨g,hg⟩ := angle_line (a w).1
  let k := g.prod (OpenPartialHomeomorph.refl ℂ)
  have hh : ∀ x ∈ b.source, (b x).1 = (a (branchMap x)).1 := by
    intro x h
    have h' := congrArg Prod.fst (hx x h)
    exact h'
  refine ⟨a.trans k,b.trans k,⟨hw',hg,trivial⟩,?_,?_,?_,?_⟩
  · ext x
    change x ∈ b.source ∧ (b x).1 ∈ g.source ∧ True ↔
      branchMap x ∈ a.source ∧ (a (branchMap x)).1 ∈ g.source ∧ True
    constructor
    · rintro ⟨hx',hx''⟩
      rw [hh x hx'] at hx''
      rw [hs] at hx'
      exact ⟨hx',hx''⟩
    · rintro ⟨hx',hx''⟩
      have hm : x ∈ b.source := by rw [hs]; exact hx'
      rw [←hh x hm] at hx''
      exact ⟨hm,hx''⟩
  · rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.trans_target,ht]
    rfl
  · intro x hx'
    change k (sq (b x)) = k (a (branchMap x))
    rw [hx x hx'.1]
  · exact fun _ h => hv _ h.1

theorem transport_local {E : Type*} [TopologicalSpace E] (e' : E ≃ₜ S3) {A : Set E}
    (h : e' '' A = range standard) (x : E) (hx : x ∈ A) :
    LocalSquare (transport e') A x := by
  let F := e'.trans sphereHomeo.symm
  have heq (y : E) : y ∈ A ↔ F y ∈ branch := by
    change y ∈ A ↔ sphereHomeo.symm (e' y) ∈ branch
    rw [← projection_branch_iff,← h]
    exact ⟨fun hy => mem_image_of_mem _ hy,by
      rintro ⟨z,hz,hzy⟩
      exact e'.injective hzy ▸ hz⟩
  have hF (y : L9) : F (transport e' y) = branchMap y := by
    change F (F.symm (branchMap y)) = _
    rw [Homeomorph.apply_symm_apply]
  obtain ⟨a,b,ha,hs,ht,hsq,hv⟩ := real_model (F x) ((heq x).mp hx)
  refine ⟨F.transOpenPartialHomeomorph a,b,ha,?_,ht,?_,?_⟩
  · ext y
    rw [hs]
    change branchMap y ∈ a.source ↔ F (transport e' y) ∈ a.source
    rw [hF]
  · intro y hy
    change squareTransverse (b y) = a (F (transport e' y))
    rw [hF,hsq _ hy]
  · exact fun y hy => (heq y).trans (hv _ hy)

end LensBranch.Local
