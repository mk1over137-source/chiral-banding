module

public import ChiralBand.Gap

public import ChiralBand.Pairing

@[expose] public section
noncomputable section
namespace Germ
open Set Module CategoryTheory CategoryTheory.Limits Simplicial HomologicalComplex
open CapHomology CapHomology.Mesh.Universal Chiral Chiral.Relative Chiral.AW
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def value (u : H4 X) : Weight X := (Module.Dual.eval ℚ _ u).comp (cl 4)
lemma value_stokes (u : H4 X) : Stokes (value u) univ := by
  intro a _
  change cl 4 (d a) u = 0
  rw [cl_d 3]; rfl
lemma value_nat (f : C(X,Y)) (u : H4 X) {x : Co Y} (k : d x = 0) :
    value u (back f x) = value (push4 f u) x := by
  have e := (reads_cl k 4).res (simplex f)
  change reads (cut 4 (back f x)) _ at e
  change cl 4 (back f x) u = _
  rw [e.cl]
  rfl

lemma value_class (t : Q ⟶ (chains (TopCat.of X)).X 4)
    (ht : t ≫ (chains (TopCat.of X)).d 4 3 = 0) {a : At (space X) 4} (h : cob a = 0) :
    value (class4 t ht) (only a) = (t ≫ ev a) (1 : ℚ) := by
  let K := chains (TopCat.of X)
  have r := reads_cl (show d (only a) = 0 by rw [d_only,h,only_zero]) 4
  rw [cut_only] at r
  have e : K.iCycles 4 ≫ ev a = K.homologyπ 4 ≫ ModuleCat.ofHom (cl 4 (only a)) := r
  have q : fourClass t ht ≫ ModuleCat.ofHom (cl 4 (only a)) = t ≫ ev a := by
    unfold fourClass
    erw [Category.assoc,← e,← Category.assoc,liftCycles_i]
  exact ConcreteCategory.congr_hom q (1:ℚ)

lemma ev_pair (x : Co X) (e : proj 2 x = x) :
    ev (pair4 x x) = cap4 (ev (cut 2 x)) ≫ ev (cut 2 x) := by
  have c (n) (h : n ≠ 2) : cut n x = 0 := (congrArg (cut n) e.symm).trans (cut_other _ h)
  apply SSet.chainComplex_hom_ext
  intro z
  erw [ιev,← Category.assoc]
  erw [gen_cap4,Category.assoc,Category.assoc,ιev,← Category.assoc,ιev,Linear.smul_comp,Category.id_comp,smul_smul]
  norm_num [pair4,c,front4,back4]

lemma rep_pick (a : Mid X) : Rep (ev (cut 2 (pick a))) a := by
  have h := reads_cl (selected a).1 2
  rw [(selected a).2.1] at h
  exact fun z => ConcreteCategory.congr_hom h z

lemma cup_closed (a : Mid X) : cob (pair4 (pick a) (pick a)) = 0 := by
  let b := ev (cut 2 (pick a))
  have h : (chains (TopCat.of X)).d 3 2 ≫ b = 0 := (rep_pick a).closed
  apply ev_inj
  erw [ev_cob,ev_zero,ev_pair _ (selected a).2.2,← Category.assoc]
  erw [← cap_boundary b h,Category.assoc,h,Limits.comp_zero]

lemma cap_value (u : H4 X) (a : Mid X) :
    value u (only (pair4 (pick a) (pick a))) = Links.formOf u a := by
  obtain ⟨t,ht,rfl⟩ := exists_class4 u
  change _ = a (capH4 X (class4 t ht) a)
  erw [value_class _ _ (cup_closed _),ev_pair _ (selected _).2.2,capH4_class4,
    capMap_eval _ _ (rep_pick a) (rep_pick a),Category.assoc]

lemma index_eq (u : H4 X) (w : Weight X) (e : ∀ a, d a = 0 → w (proj 4 a) = value u a) :
    Links.signature u = Level.total (middle w) := by
  have q : LinearMap.BilinMap.toQuadraticMap (middle w) = Links.formOf u := by
    ext a
    let y := pair4 (pick a) (pick a)
    have m := e (only y) (by rw [d_only,show cob y = 0 from cup_closed a,only_zero])
    rw [show proj 4 (only y) = only y by change only (cut 4 (only y)) = _; rw [cut_only]] at m
    change w (only y) = value u (only (pair4 (pick a) (pick a))) at m
    rw [cap_value u a] at m
    change (2:ℚ)⁻¹ * (w (only y) + w (only y)) = _
    rw [m]
    exact (show ∀ b : ℚ, (2:ℚ)⁻¹ * (b+b) = b from fun b => by ring) _
  erw [Links.signature,Level.total,q]
  rfl

end Germ
end
noncomputable section
namespace Germ
open Set Module Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X,Y)} {g : C(Y,Z)} {x : Co X} {y : Co Y} {z : Co Z}

def Placed (f : C(X,Y)) (x : Co X) (y : Co Y) : Prop :=
  supp y ⊆ range f ∧ back f y - x ∈ off foot univ

lemma Placed.supp_eq (h : Placed f x y) (j : IsOpenEmbedding f) :
    supp y = f '' supp x := by
  rw [← supp_same h.2,supp_back j,image_preimage_eq_of_subset h.1]

lemma Placed.deriv (h : Placed f x y) : Placed f (d x) (d y) := by
  have a := stable _ _ h.2
  rw [map_sub,d_pull] at a
  exact ⟨(supp_d _).trans h.1,a⟩

lemma Placed.zero (j : IsOpenEmbedding f) (e : Placed f x y) (k : x ∈ off foot univ) :
    y ∈ off foot univ := by
  rw [← supp_null,e.supp_eq j,supp_null.mpr k,image_empty]

lemma Placed.sub {a : Co X} {b : Co Y} (e : Placed f x y) (k : Placed f a b) :
    Placed f (x-a) (y-b) := by
  refine ⟨(supp_diff _ _).trans (union_subset e.1 k.1),?_⟩
  rw [map_sub,sub_sub_sub_comm]
  exact Submodule.sub_mem _ e.2 k.2

lemma Placed.proj (h : Placed f x y) (n : ℕ) :
    Placed f (Germ.proj n x) (Germ.proj n y) := by
  refine ⟨(only_supp _ _).trans h.1,?_⟩
  intro p i
  filter_upwards [h.2 p i] with a e
  change only (cut n y) (push f a) - only (cut n x) a = 0
  rw [only_cut,only_cut,show (push f a).1 = a.1 from rfl]
  split
  · exact e
  · exact sub_zero _

lemma place [RegularSpace Y] (j : IsOpenEmbedding f) (k : IsCompact (supp x)) :
    ∃ y, Placed f x y := by
  obtain ⟨y,s,t⟩ := pushable j x k
  exact ⟨y,by rw [s]; exact image_subset_range ..,t⟩

lemma place_cycle [RegularSpace Y] (j : IsOpenEmbedding f) (k : IsCompact (supp x))
    (e : d x = 0) : ∃ y, d y = 0 ∧ Placed f x y := by
  obtain ⟨y,d,s,t⟩ := closed_lift j k e
  exact ⟨y,d,by rw [s]; exact image_subset_range ..,t⟩

lemma retract (j : IsOpenEmbedding f) {v : Weight Y} (c : Clean v) :
    ∃ w : Weight X, ∀ a b, Placed f a b → w a = v b := by
  obtain ⟨u,l,r⟩ := meld (off foot (range f)ᶜ) (off foot (range f)) v 0 (by
    intro a i k
    apply c
    rw [← compl_union_self (range f),off_union]
    exact ⟨i,k⟩)
  obtain ⟨b,h⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.mpr (back_surj j.injective))
  refine ⟨u.comp b,fun x y t => ?_⟩
  have p : back f (y-b x) ∈ off foot univ := by
    rw [map_sub,show back f (b x) = x from LinearMap.congr_fun h x]
    exact t.2
  have q : u (y-b x) = 0 := r _ ((range_null j).mp p)
  rw [map_sub,sub_eq_zero] at q
  exact q.symm.trans (l _ (supp_sub.mp t.1))

end Germ
end
noncomputable section
namespace Germ
open Set Module Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X,Y)} {x y z : Co X} {p : X}

def Same (p : X) (x y : Co X) : Prop := x - y ∈ off foot {p}

lemma Same.iff : Same p x y ↔ p ∉ supp (x-y) := by
  exact ⟨fun h => not_not.mpr (h p rfl),by rintro h _ rfl; exact not_not.mp h⟩

lemma Same.refl (p : X) (x : Co X) : Same p x x := by
  unfold Same
  rw [sub_self]; exact Submodule.zero_mem _
lemma Same.symm (h : Same p x y) : Same p y x := by
  have a := (off foot {p}).neg_mem h
  rwa [neg_sub] at a
lemma Same.trans (h : Same p x y) (k : Same p y z) : Same p x z := by
  have a := (off foot {p}).add_mem h k
  rwa [sub_add_sub_cancel] at a

lemma Same.null (h : Same p x y) (i : supp x ⊆ {p}) (j : supp y ⊆ {p}) :
    x - y ∈ off foot univ := by
  apply supp_null.mp
  exact eq_empty_of_forall_notMem fun a k =>
    (show a = p from union_subset i j (supp_diff x y k)) ▸ Same.iff.mp h <| k

lemma narrow {π : X → Y} (h : IsLocalHomeomorph π) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsOpenEmbedding (π ∘ (Subtype.val : U → X)) := by
  refine ⟨(h.localInverseAt p).target,(h.localInverseAt p).open_target,
    h.self_mem_localInverseAt_target,?_⟩
  apply (h.comp (h.localInverseAt p).open_target.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    ).isOpenEmbedding_of_injective
  exact fun a b e => Subtype.ext (h.injOn_localInverseAt_target a.2 b.2 e)

lemma preimage_supp (j : IsLocalHomeomorph f) (a : Co Y) :
    supp (back f a) = f ⁻¹' supp a := by
  ext p
  obtain ⟨U,o,i,k⟩ := narrow j p
  have u : IsOpenEmbedding (inc (U := U)) := o.isOpenEmbedding_subtypeVal
  have z : IsOpenEmbedding (f.comp (inc (U := U))) := k
  have r : inc ⁻¹' supp (back f a) = (f.comp (inc (U := U))) ⁻¹' supp a := by
    rw [← supp_back u,← supp_back z,back_comp]
  exact Set.ext_iff.mp r ⟨p,i⟩

lemma Same.back_iff (j : IsLocalHomeomorph f) {a b : Co Y} :
    Same p (back f a) (back f b) ↔ Same (f p) a b := by
  rw [Same.iff,Same.iff,← map_sub,preimage_supp j]
  rfl

lemma up [RegularSpace Y] (j : IsLocalHomeomorph f) (e : Spot p x) :
    ∃ a, Spot (f p) a ∧ Same p (back f a) x := by
  obtain ⟨U,o,i,k⟩ := narrow j p
  let q : U := ⟨p,i⟩
  have u : IsOpenEmbedding (inc (U := U)) := o.isOpenEmbedding_subtypeVal
  have z : IsOpenEmbedding (f.comp (inc (U := U))) := k
  obtain ⟨a,t,r⟩ := spot_lift z (Spot.back (p := q) u e)
  exact ⟨a,t,(Same.back_iff (p := q) u.isLocalHomeomorph).mp
    (off_le _ (subset_univ _) r)⟩

lemma down [RegularSpace X] (j : IsLocalHomeomorph f) {a : Co Y} (e : Spot (f p) a) :
    ∃ x, Spot p x ∧ Same p (back f a) x := by
  obtain ⟨U,o,i,k⟩ := narrow j p
  let q : U := ⟨p,i⟩
  have u : IsOpenEmbedding (inc (U := U)) := o.isOpenEmbedding_subtypeVal
  have z : IsOpenEmbedding (f.comp (inc (U := U))) := k
  obtain ⟨b,t,r⟩ := spot_lift u (Spot.back (p := q) z e)
  exact ⟨b,t,Same.symm ((Same.back_iff (p := q) u.isLocalHomeomorph).mp
    (off_le _ (subset_univ _) r))⟩

lemma Ori.same (o : Ori X) (h : Same p x y) (a : Spot p x) (b : Spot p y) :
    o.label p x a = o.label p y b := by
  obtain ⟨_,_,i,_,t⟩ := o.localize p
  obtain ⟨w,c,m⟩ := t.clean
  rw [← m.point p i x a,← m.point p i y b,← sub_eq_zero,← map_sub]
  exact c _ (h.null a.bound b.bound)

end Germ
end
noncomputable section
namespace Germ
open Set Module Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  {f : C(X,Y)} {x : Co X} {y : Co Y} {p : X}

def bring (j : IsLocalHomeomorph f) (o : Ori Y) : Label X :=
  fun _ _ h => o.label _ (up j h).choose (up j h).choose_spec.1

omit [T2Space X] [LocallyCompactSpace X] in
lemma bring_eval (j : IsLocalHomeomorph f) (o : Ori Y) (e : Spot p x)
    (k : Spot (f p) y) (a : Same p (back f y) x) :
    bring j o p x e = o.label (f p) y k :=
  o.same ((Same.back_iff j).mp ((up j e).choose_spec.2.trans a.symm)) _ _

omit [T2Space X] in
lemma bring_local (j : IsLocalHomeomorph f) (o : Ori Y) (p : X) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ w, Matches w (bring j o) U := by
  obtain ⟨U,u,i,h⟩ := narrow j p
  have a : IsOpenEmbedding (inc (U := U)) := u.isOpenEmbedding_subtypeVal
  have b : IsOpenEmbedding (f.comp (inc (U := U))) := h
  obtain ⟨V,v,k,_,l⟩ := o.localize (f p)
  obtain ⟨w,c,t⟩ := l.clean
  obtain ⟨r,m⟩ := retract b c
  obtain ⟨K,dK,pi,e⟩ := exists_compact_subset (u.inter (v.preimage f.continuous)) ⟨i,k⟩
  have q : interior K ⊆ range (inc (U := U)) := by
    rw [inc_range]; exact interior_subset.trans (e.trans inter_subset_left)
  refine ⟨interior K,isOpen_interior,pi,r.comp (back inc),?_,?_⟩
  · intro z s
    have hc := compact_back a (s.trans q)
      (dK.of_isClosed_subset (supp_closed _) (s.trans interior_subset))
    obtain ⟨y,t'⟩ := place b hc
    rw [LinearMap.comp_apply,← d_pull,m _ _ t'.deriv]
    apply t.stokes
    rw [t'.supp_eq b,supp_back a]
    rintro _ ⟨x,i,rfl⟩
    exact (e (interior_subset (s i))).2
  · intro x g z sz
    let x' : U := ⟨x,(e (interior_subset g)).1⟩
    have hx : Spot x' (back inc z) := Spot.back (p := x') a sz
    obtain ⟨y,ky,d⟩ := spot_lift b hx
    have py : Placed (f.comp (inc (U := U))) (back inc z) y :=
      ⟨ky.bound.trans (singleton_subset_iff.mpr (mem_range_self _)),d⟩
    rw [LinearMap.comp_apply,m _ _ py,t.point (f x) (e (interior_subset g)).2 y ky]
    exact (bring_eval j o sz ky ((Same.back_iff (p := x') a.isLocalHomeomorph).mp
      (off_le _ (subset_univ _) d))).symm

def raiseAlong (j : IsLocalHomeomorph f) (o : Ori Y) : Ori X where
  chart p := by
    obtain ⟨U,v,k,h⟩ := narrow j p
    exact (AtFour.pull (p := (⟨p,k⟩ : U)) h (o.chart (f p))).push v.isOpenEmbedding_subtypeVal
  label := bring j o
  live p := by
    obtain ⟨a,e,h⟩ := o.live (f p)
    obtain ⟨b,t,q⟩ := down j e
    exact ⟨b,t,by rw [bring_eval j o t e q]; exact h⟩
  localize := bring_local j o

lemma raised (j : IsLocalHomeomorph f) (o : Ori Y) (e : Spot p x)
    (k : Spot (f p) y) (a : Same p (back f y) x) :
    (raiseAlong j o).label p x e = o.label (f p) y k := bring_eval j o e k a

namespace Ori
omit [T2Space X] [LocallyCompactSpace X] in
lemma ext {a b : Ori X} (h : ∀ p x t, a.label p x t = b.label p x t) : a = b := by
  have k : a.label = b.label := funext fun p => funext fun x => funext (h p x)
  cases a; cases b; cases k; rfl

instance : Neg (Ori X) where
  neg a := {
    chart := a.chart
    label := fun p x t => -a.label p x t
    live := fun p => by
      obtain ⟨x,t,e⟩ := a.live p
      exact ⟨x,t,neg_ne_zero.mpr e⟩
    localize := fun p => by
      obtain ⟨U,o,i,w,t⟩ := a.localize p
      exact ⟨U,o,i,-w,fun x s => by rw [LinearMap.neg_apply,t.stokes _ s,neg_zero],
        fun q j y e => congrArg Neg.neg (t.point q j y e)⟩ }

end Ori
end Germ
end
noncomputable section
namespace Germ
open Set Module Topology
variable {X : Type} [TopologicalSpace X]

lemma openChart (o : Ori X) (p : X) : ∃ f : OpenPartialHomeomorph X Ball, p ∈ f.source := by
  obtain ⟨U,u,i,_,⟨e⟩⟩ := o.chart p _ isOpen_univ (mem_univ p)
  let f := (Subtype.val : U → X) ∘ e.symm
  have j : IsOpenEmbedding f := u.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  exact ⟨(j.toOpenPartialHomeomorph f).symm,e ⟨p,i⟩,by simp [f]⟩

abbrev model (o : Ori X) : ChartedSpace Ball X where
  atlas := range fun p => (openChart o p).choose
  chartAt p := (openChart o p).choose
  mem_chart_source p := (openChart o p).choose_spec
  chart_mem_atlas p := ⟨p,rfl⟩

lemma Ori.lc (u : Ori X) : LocallyCompactSpace X :=
  let := model u
  ChartedSpace.locallyCompactSpace Ball X

variable {Y : Type} [TopologicalSpace Y] [T2Space X] [T2Space Y]

def along {f : C(X,Y)} (j : IsLocalHomeomorph f) (u : Ori Y) : Ori X :=
  let := model u
  let := u.lc
  let : ChartedSpace Ball X := {
    atlas := range fun x ↦ (j.localInverseAt x).symm.trans (chartAt Ball (f x))
    chartAt x := (j.localInverseAt x).symm.trans (chartAt Ball (f x))
    mem_chart_source x := by simp
    chart_mem_atlas x := ⟨x,rfl⟩ }
  let := ChartedSpace.locallyCompactSpace Ball X
  raiseAlong j u

end Germ
end
noncomputable section
namespace Germ
open Set Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Fiber (X : Type) [TopologicalSpace X] (p : X) := ∀ g, Spot p g → ℚ
instance : CoeFun (Ori X) (fun _ => ∀ p, Fiber X p) := ⟨Ori.label⟩
instance : InvolutiveNeg (Ori X) where
  neg_neg _ := Ori.ext fun _ _ _ => neg_neg _

variable [T2Space X] [T2Space Y]
    [T2Space Z] {f : X → Y} {g : Y → Z}

def Ori.comap (u : Ori Y) (i : IsOpenEmbedding f) : Ori X :=
  along (f := ⟨f,i.continuous⟩) i.isLocalHomeomorph u

abbrev omap (i : IsOpenEmbedding f) : C(X,Y) := ⟨f,i.continuous⟩

lemma Ori.back (u : Ori Y) (i : IsOpenEmbedding f) (p : X) (y : Co Y)
    (e : Spot (f p) y) :
    u.comap i p (Germ.back (omap i) y) (e.back (f := omap i) i) = u (f p) y e := by
  have := u.lc
  have := i.locallyCompactSpace
  exact raised (f := omap i) i.isLocalHomeomorph u _ e (Same.refl p (Germ.back (omap i) y))

lemma Ori.comap_id (u : Ori X) : u.comap IsOpenEmbedding.id = u :=
  Ori.ext fun p x t => u.back IsOpenEmbedding.id p x t

lemma Ori.comap_congr {f' : X → Y} (u : Ori Y) (i : IsOpenEmbedding f) (i' : IsOpenEmbedding f')
    (e : f = f') : u.comap i = u.comap i' := by subst f'; rfl

lemma Ori.comap_neg (u : Ori Y) (i : IsOpenEmbedding f) : (-u).comap i = -(u.comap i) :=
  Ori.ext fun _ _ _ => rfl

lemma raised_twice {a : C(X,Y)} {b : C(Y,Z)} (i : IsLocalHomeomorph a)
    (j : IsLocalHomeomorph b) (u : Ori Z) :
    along i (along j u) = along (f := b.comp a) (j.comp i) u := by
  refine Ori.ext fun p x e => ?_
  have := u.lc
  have := (along j u).lc
  have := (along i (along j u)).lc
  obtain ⟨y,k,r⟩ := up i e
  obtain ⟨z,t,s⟩ := up j k
  have h := ((Same.back_iff (p := p) i).mpr s).trans r
  exact (raised i _ _ k r).trans ((raised j u k t s).trans
    (raised (f := b.comp a) (j.comp i) u e t h).symm)

lemma Ori.comap_comap (u : Ori Z) (j : IsOpenEmbedding g) (i : IsOpenEmbedding f) :
    (u.comap j).comap i = u.comap (j.comp i) :=
  raised_twice (a := omap i) (b := omap j) i.isLocalHomeomorph j.isLocalHomeomorph u

lemma Ori.comap_comap_of_comp_eq {k : X → Z} (u : Ori Z) (j : IsOpenEmbedding g)
    (i : IsOpenEmbedding f) (t : IsOpenEmbedding k) (r : g ∘ f = k) :
    (u.comap j).comap i = u.comap t :=
  (u.comap_comap j i).trans (u.comap_congr _ t r)

lemma Ori.from_open {u v : Ori Y} (j : IsOpenEmbedding f) (p : X)
    (h : u.comap j p = v.comap j p) : u (f p) = v (f p) := by
  funext y e
  rw [← u.back j p y e,← v.back j p y e,h]

end Germ
open Germ Topology
namespace Chiral.Carrier
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space X] [T2Space Y]
  [T2Space Z] {f : X → Y} {g : Y → Z}

def raise (i : IsLocalHomeomorph f) (u : Ori Y) : Ori X :=
  along (f := ⟨f,i.continuous⟩) i u
lemma raise_raise (i : IsLocalHomeomorph f) (j : IsLocalHomeomorph g) (u : Ori Z) :
    raise i (raise j u) = raise (j.comp i) u :=
  raised_twice (a := ⟨f,i.continuous⟩) (b := ⟨g,j.continuous⟩) i j u
lemma raise_eq (j : IsOpenEmbedding f) (u : Ori Y) :
    raise j.isLocalHomeomorph u = u.comap j := rfl
lemma raise_comap (j : IsLocalHomeomorph g) (u : Ori Z) (i : IsOpenEmbedding f)
    (t : IsOpenEmbedding (g ∘ f)) : (raise j u).comap i = u.comap t :=
  raise_raise i.isLocalHomeomorph j u
lemma raise_neg (i : IsLocalHomeomorph f) (u : Ori Y) :
    raise i (-u) = -raise i u := Ori.ext fun _ _ _ => rfl
lemma raise_congr {f' : X → Y} (i : IsLocalHomeomorph f) (j : IsLocalHomeomorph f')
    (e : f = f') (u : Ori Y) : raise i u = raise j u := by subst f'; rfl
end Chiral.Carrier
end
noncomputable section
namespace Germ
open Set Topology
variable {X Y K W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    [TopologicalSpace W] {i : X → K} {j : Y → K}

def viaOpen (hi : IsOpenEmbedding i) (u : Ori X) (p : X) : Fiber K (i p) :=
  fun g h => u p (back (omap hi) g) (Spot.back (f := omap hi) hi h)

lemma viaOpen_local (hi : IsOpenEmbedding i) (u : Ori X) (s : Label K)
    (m : ∀ p, s (i p) = viaOpen hi u p) (p : X) :
    ∃ U, IsOpen U ∧ i p ∈ U ∧ ∃ w, Matches w s U := by
  obtain ⟨U,o,t,w,h⟩ := u.localize p
  refine ⟨i '' U,hi.isOpenMap U o,mem_image_of_mem _ t,w.comp (back (omap hi)),?_,?_⟩
  · intro a k
    rw [LinearMap.comp_apply,← d_pull]
    apply h.stokes
    rw [supp_back (f := omap hi) hi]
    exact (preimage_mono k).trans (preimage_image_eq _ hi.injective).le
  · rintro _ ⟨x,b,rfl⟩ y e
    rw [m x]
    exact h.point x b _ _

variable [T2Space K] [LocallyCompactSpace K]

lemma viaOpen_live (hi : IsOpenEmbedding i) (u : Ori X) (p : X) :
    ∃ g, ∃ h : Spot (i p) g, viaOpen hi u p g h ≠ 0 := by
  obtain ⟨x,k,t⟩ := u.live p
  obtain ⟨g,e,r⟩ := spot_lift (f := omap hi) hi k
  exact ⟨g,e,fun m => t ((u.same (off_le _ (subset_univ _) r)
    (Spot.back (f := omap hi) hi e) k).symm.trans m)⟩

variable [T2Space X] [T2Space Y]
    [T2Space W]

lemma viaOpen_comap (hi : IsOpenEmbedding i) (u : Ori X) (s : Ori K)
    (m : ∀ p, s (i p) = viaOpen hi u p) : s.comap hi = u := by
  refine Ori.ext fun p x h => ?_
  obtain ⟨g,e,r⟩ := spot_lift (f := omap hi) hi h
  have k : Same p (back (omap hi) g) x := off_le _ (subset_univ _) r
  have := u.lc
  have eq := raised (f := omap hi) hi.isLocalHomeomorph s h e k
  change _ = s (i p) g e at eq
  rw [m p] at eq
  exact eq.trans (u.same k _ h)

lemma joint (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (all : ∀ k, (∃ a, i a = k) ∨ ∃ b, j b = k)
    (u : Ori X) (v : Ori Y)
    (agree : ∀ a b (h : i a = j b), h ▸ viaOpen hi u a = viaOpen hj v b) :
    ∃ o : Ori K, o.comap hi = u ∧ o.comap hj = v := by
  have ex (k : K) : ∃ s : Fiber K k,
      (∀ a (h : i a = k), h ▸ viaOpen hi u a = s) ∧
      ∀ b (h : j b = k), h ▸ viaOpen hj v b = s := by
    rcases all k with ⟨a,rfl⟩|⟨b,rfl⟩
    · refine ⟨viaOpen hi u a,fun x h => ?_,fun y h => ?_⟩
      · cases hi.injective h; rfl
      · have rev {x z : K} (r : z = x) (a : Fiber K x) (b : Fiber K z)
            (e : r.symm ▸ a = b) : r ▸ b = a := by subst x; exact e.symm
        exact rev h _ _ (agree a y h.symm)
    · refine ⟨viaOpen hj v b,fun x h => agree x b h,fun y h => ?_⟩
      cases hj.injective h; rfl
  let s : Label K := fun k => (ex k).choose
  have a (x) : s (i x) = viaOpen hi u x := ((ex _).choose_spec.1 x rfl).symm
  have b (y) : s (j y) = viaOpen hj v y := ((ex _).choose_spec.2 y rfl).symm
  let o : Ori K := {
    chart := fun k => by
      rcases all k with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact (u.chart x).push hi
      · exact (v.chart y).push hj
    label := s
    live := fun k => by
      rcases all k with ⟨x,rfl⟩|⟨y,rfl⟩
      · rw [a]; exact viaOpen_live hi u x
      · rw [b]; exact viaOpen_live hj v y
    localize := fun k => by
      rcases all k with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact viaOpen_local hi u s a x
      · exact viaOpen_local hj v s b y }
  exact ⟨o,viaOpen_comap hi u o a,viaOpen_comap hj v o b⟩

omit [T2Space K] [LocallyCompactSpace K] in
lemma viaOpen_comp (hi : IsOpenEmbedding i) (u : Ori X) {f : W → X}
    (hf : IsOpenEmbedding f) (x : W) :
    viaOpen hi u (f x) = viaOpen (hi.comp hf) (u.comap hf) x :=
  funext fun _ => funext fun e => (u.back hf x _ (Spot.back (f := omap hi) hi e)).symm

omit [T2Space K] [LocallyCompactSpace K] in
lemma overlap (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (u : Ori X) (v : Ori Y)
    {f : W → X} (hf : IsOpenEmbedding f) {g : W → Y} (hg : IsOpenEmbedding g)
    (fg : i ∘ f = j ∘ g) (agree : u.comap hf = v.comap hg) (x : W) (h : i (f x) = j (g x)) :
    h ▸ viaOpen hi u (f x) = viaOpen hj v (g x) := by
  have same {a b : W → K} (e : a = b) (p : IsOpenEmbedding a) (q : IsOpenEmbedding b)
      (t : a x = b x) (s : Ori W) : t ▸ viaOpen p s x = viaOpen q s x := by
    subst b; rfl
  rw [viaOpen_comp hi u hf,viaOpen_comp hj v hg,agree]
  exact same fg (hi.comp hf) (hj.comp hg) h _

end Germ
end
noncomputable section
namespace Germ
open Set Topology
variable {X : Type} [TopologicalSpace X] {p : X} {U : Set X} {s t : Label X}

def Local (s : Label X) : Prop := ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ w, Matches w s U

lemma Local.sub (h : Local s) (k : Local t) : Local (fun p g e => s p g e - t p g e) := by
  intro x
  obtain ⟨U,u,i,w,a⟩ := h x
  obtain ⟨V,v,j,y,b⟩ := k x
  exact ⟨_,u.inter v,⟨i,j⟩,w-y,fun z q => by
    rw [LinearMap.sub_apply,a.stokes _ (q.trans inter_subset_left),
      b.stokes _ (q.trans inter_subset_right),sub_zero],
    fun p m g e => congrArg₂ (· - ·) (a.point p m.1 g e) (b.point p m.2 g e)⟩

lemma Local.smul (h : Local s) (r : ℚ) : Local (fun p g e => r • s p g e) := by
  intro x
  obtain ⟨U,u,i,w,a⟩ := h x
  exact ⟨U,u,i,r • w,fun z q => by rw [LinearMap.smul_apply,a.stokes _ q,smul_zero],
    fun p m g e => congrArg (r • ·) (a.point p m g e)⟩

lemma on_disk (h : Disk U) {w : Weight X} (k : Matches w s U)
    (i : p ∈ U) (e : s p = (fun _ _ => 0)) : ∀ q ∈ U, s q = (fun _ _ => 0) := by
  obtain ⟨y,f,r⟩ := h _ i
  have z : w y = 0 := by rw [k.point _ i _ f,e]
  intro q j
  funext g t
  obtain ⟨a,v,b,c⟩ := r g t.closed (t.bound.trans (singleton_subset_iff.mpr j))
  have m := k.stokes v c
  rw [← b,map_sub,map_smul,z,smul_zero,sub_zero,k.point _ j _ t] at m
  exact m

variable [T2Space X] [LocallyCompactSpace X]
lemma Local.clopen (h : Local s) (b : ∀ p : X, AtFour p) : IsClopen {p | s p = (fun _ _ => 0)} := by
  have loc (p : X) : ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V, (s q = (fun _ _ => 0) ↔ s p = (fun _ _ => 0)) := by
    obtain ⟨U,o,i,w,k⟩ := h p
    obtain ⟨V,v,j,t,g⟩ := (b p).disk o i
    exact ⟨V,v,j,fun q m => ⟨fun z => on_disk g (k.mono t) m z _ j,
      fun z => on_disk g (k.mono t) j z _ m⟩⟩
  constructor
  · apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_
    obtain ⟨V,v,j,t⟩ := loc p
    exact ⟨V,fun q k z => hp ((t q k).mp z),v,j⟩
  · refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_
    obtain ⟨V,v,j,t⟩ := loc p
    exact ⟨V,fun q k => (t q k).mpr hp,v,j⟩

lemma spread (u v : Ori X) {p q} (γ : Path p q) (e : u p = v p) : u q = v q := by
  have h : IsClopen {x | u x = v x} := by
    have a := Local.clopen (Local.sub u.localize v.localize) u.chart
    simpa only [funext_iff,sub_eq_zero] using a
  exact (isPreconnected_range γ.continuous).subset_isClopen h
    ⟨p,γ.source_mem_range,e⟩ γ.target_mem_range

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma back_sub (f : C(X,Y)) (a : Co Y) : supp (back f a) ⊆ f ⁻¹' supp a := by
  intro x h k
  apply h
  obtain ⟨U,o,t⟩ := k
  exact ⟨f ⁻¹' U,f.continuous.continuousAt o,fun s i =>
    t (push f s) (by rw [push_foot]; exact image_subset_iff.mpr i)⟩

lemma backs {f g : C(X,Y)} {p : X} (h : ∀ᶠ x in 𝓝 p, f x = g x) (a : Co Y) :
    ∀ᶠ s in micro foot p, back f a s = back g a s := by
  refine ⟨_,h,?_⟩
  rintro ⟨n,z⟩ hi
  have e : (simplex f).app _ z = (simplex g).app _ z := by
    apply ((TopCat.of Y).toSSetObjEquiv _).injective
    ext t
    exact hi (mem_range_self t)
  change a ⟨n,(simplex f).app _ z⟩ = a ⟨n,(simplex g).app _ z⟩
  rw [e]

abbrev mirror (X : Type) [TopologicalSpace X] : X × ℝ ≃ₜ X × ℝ :=
  (Homeomorph.refl X).prodCongr (Homeomorph.neg ℝ)
abbrev rev (X : Type) [TopologicalSpace X] : C(X × ℝ,X × ℝ) :=
  ⟨mirror X,(mirror X).continuous⟩
def fold (X : Type) [TopologicalSpace X] : C(X × ℝ,X × ℝ) :=
  ⟨fun p => (p.1,|p.2|),by fun_prop⟩

lemma cancel_fold {p : X × ℝ} (k : 0 < p.2) {x : Co (X × ℝ)} (h : Spot p x) :
    back (fold X) x - (x + back (rev X) x) ∈ off foot univ := by
  intro q _
  rcases lt_trichotomy 0 q.2 with a|a|a
  · have m : ∀ᶠ z in 𝓝 q, fold X z = ContinuousMap.id _ z :=
      (show ∀ᶠ z in 𝓝 q, 0 < z.2 from continuous_snd.continuousAt (Ioi_mem_nhds a)).mono fun _ e => Prod.ext rfl (abs_of_pos e)
    have n : q ∉ supp (back (rev X) x) := by
      intro t
      have e : -q.2 = p.2 := congrArg Prod.snd (show rev X q = p from h.bound (back_sub _ _ t))
      linarith
    filter_upwards [backs m x,not_not.mp n] with s e b
    change back (fold X) x s - (x s + back (rev X) x s) = 0
    rw [e,b,add_zero]; exact sub_self _
  · have n : q ∉ supp x := fun t => k.ne (a.trans (congrArg Prod.snd (h.bound t)))
    have l : q ∉ supp (back (rev X) x) := by
      intro t
      have e : -q.2 = p.2 := congrArg Prod.snd (h.bound (back_sub _ _ t))
      linarith
    have j : q ∉ supp (back (fold X) x) := by
      intro t
      have e : |q.2| = p.2 := congrArg Prod.snd (h.bound (back_sub _ _ t))
      rw [← a,abs_zero] at e
      exact k.ne e
    filter_upwards [not_not.mp n,not_not.mp l,not_not.mp j] with s e b c
    simp [e,b,c]
  · have m : ∀ᶠ z in 𝓝 q, fold X z = rev X z :=
      (show ∀ᶠ z in 𝓝 q, z.2 < 0 from continuous_snd.continuousAt (Iio_mem_nhds a)).mono fun _ e => Prod.ext rfl (abs_of_neg e)
    have n : q ∉ supp x := fun t => (lt_asymm a ((congrArg Prod.snd
      (show q = p from h.bound t)).symm ▸ k))
    filter_upwards [backs m x,not_not.mp n] with s e b
    simp [e,b]

end Germ
end
noncomputable section
namespace Germ
open Set Topology
variable {X : Type} [TopologicalSpace X]
lemma twice (q : X × ℝ) : rev X (rev X q) = q := Prod.ext rfl (neg_neg _)

lemma fold_zero {U V : Set (X × ℝ)} (g : Disk V) (i : fold X ⁻¹' V ⊆ U)
    {w : Weight (X × ℝ)} (c : Clean w) (k : Stokes w U)
    {p q : X × ℝ} (m : q ∈ V) (b : q.2 < 0) (j : p ∈ V)
    {x : Co (X × ℝ)} (t : Spot p x) : w (back (fold X) x) = 0 := by
  obtain ⟨y,f,r⟩ := g q m
  obtain ⟨a,v,e,s⟩ := r x t.closed (t.bound.trans (singleton_subset_iff.mpr j))
  have n : w (back (fold X) y) = 0 := by
    apply c
    rw [← supp_null]
    refine eq_empty_of_forall_notMem fun z h => ?_
    have u : |z.2| = q.2 := congrArg Prod.snd
      (show fold X z = q from f.bound (back_sub _ _ h))
    exact (abs_nonneg _).not_gt (u.symm ▸ b)
  have h := k (back (fold X) v) ((back_sub _ _).trans ((preimage_mono s).trans i))
  rw [d_pull,← e,map_sub,map_smul,map_sub,map_smul,n,smul_zero,sub_zero] at h
  exact h

lemma reflect_at {p : X × ℝ} (o : Ori (X × ℝ)) [T2Space X]
    {U : Set (X × ℝ)} {w : Weight (X × ℝ)} (h : Matches w o.label U)
    (a : p ∈ U) (b : rev X p ∈ U) (t : 0 < p.2) (c : Clean w)
    (z : ∀ x, Spot p x → w (back (fold X) x) = 0) :
    o.comap (mirror X).isOpenEmbedding p = (-o) p := by
  have := o.lc
  funext x e
  have f : Spot (rev X p) (back (rev X) x) := by
    apply Spot.back (f := rev X) (mirror X).isOpenEmbedding
    rwa [twice]
  have l : back (rev X) (back (rev X) x) = x := by
    have y : (rev X).comp (rev X) = ContinuousMap.id _ := ContinuousMap.ext twice
    rw [← back_comp,y]
    rfl
  have s : Same p (back (rev X) (back (rev X) x)) x := by rw [l]; exact Same.refl p x
  have d := raised (f := rev X) (mirror X).isOpenEmbedding.isLocalHomeomorph o e f s
  apply d.trans
  change o (rev X p) _ f = -o p x e
  have q := c _ (cancel_fold t e)
  rw [map_sub,map_add,z _ e,zero_sub,neg_eq_zero,add_eq_zero_iff_neg_eq] at q
  rw [← h.point p a x e,← h.point _ b _ f]
  exact q.symm

lemma sides {V : Set (X × ℝ)} (v : IsOpen V) {p : X} (i : (p,0) ∈ V) :
    ∃ r : ℝ, 0 < r ∧ (p,r) ∈ V ∧ (p,-r) ∈ V := by
  have k : (fun t : ℝ => (p,t)) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    (v.preimage (by fun_prop)).mem_nhds i
  obtain ⟨ε,h,j⟩ := Metric.mem_nhds_iff.mp k
  obtain ⟨r,t,e⟩ := exists_between h
  exact ⟨r,t,j (by simpa [Metric.mem_ball,abs_of_pos t] using e),
    j (by simpa [Metric.mem_ball,abs_of_pos t] using e)⟩

-- Folding the real coordinate identifies the two halves with opposite signs.
lemma flop_rev [T2Space X] (o : Ori (X × ℝ)) :
    o.comap (mirror X).isOpenEmbedding = -o := by
  have := o.lc
  refine Ori.ext fun ⟨p,t⟩ => ?_
  obtain ⟨U,u,i,_,l⟩ := o.localize (p,0)
  obtain ⟨w,c,h⟩ := l.clean
  have b : rev X (p,0) ∈ U := by rw [show rev X (p,0) = (p,0) from Prod.ext rfl neg_zero]; exact i
  obtain ⟨V,v,j,k,g⟩ := (o.chart (p,0)).disk
    (u.inter (u.preimage (rev X).continuous)) ⟨i,b⟩
  have s : fold X ⁻¹' V ⊆ U := by
    intro q m
    change fold X q ∈ V at m
    rcases le_total 0 q.2 with a|a
    · rw [show fold X q = q from Prod.ext rfl (abs_of_nonneg a)] at m
      exact (k m).1
    · rw [show fold X q = rev X q from Prod.ext rfl (abs_of_nonpos a)] at m
      exact (twice q) ▸ (show rev X (rev X q) ∈ U from (k m).2)
  obtain ⟨r,a,m,z⟩ := sides v j
  have e := reflect_at o h (k m).1 (k m).2 a c
    (fun _ y => fold_zero g s c h.stokes z (neg_neg_of_pos a) m y)
  let γ : Path (p,r) (p,t) := {
    toFun := fun a => (p, (1-a.val)*r + a.val*t)
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }
  rw [spread _ _ γ e]
  exact fun _ _ => rfl

end Germ
end
noncomputable section
namespace Germ
open Set Module Topology
variable {X : Type} [TopologicalSpace X]

lemma dim4 : finrank ℝ Ball = 4 := by simp [Ball,CapHomology.SphereCuts.R]
variable [T2Space X] [CompactSpace X] (o : Ori X)

lemma integral : ∃ w, Clean w ∧ Matches w o.label univ := by
  let := model o
  exact integrate dim4 o

def vol : Weight X := (integral o).choose
lemma pure_vol : Clean (vol o) := (integral o).choose_spec.1
lemma law : Matches (vol o) o.label univ := (integral o).choose_spec.2

include o in
lemma determine {U : Set X} (h : IsOpen U) : Detect U := by
  let := model o
  exact detect dim4 h

lemma coincide (w : Weight X) (h : Matches w o.label univ) {x : Co X} (k : d x = 0) :
    vol o (proj 4 x) = w (proj 4 x) := by
  apply sub_eq_zero.mp
  apply determine o isOpen_univ (vol o - w) _ _ x k (subset_univ _)
  · intro a s
    exact sub_eq_zero.mpr (((law o).stokes _ s).trans (h.stokes _ s).symm)
  · intro p i g e
    exact sub_eq_zero.mpr (((law o).point p i g e).trans (h.point p i g e).symm)

abbrev B := middle (vol o)
include o in
lemma fin : FiniteDimensional ℚ (Mid X) := by
  let := model o
  exact finite dim4 (pure_vol o) (law o)
lemma reg : (B o).Nondegenerate := by
  let := model o
  exact regular dim4 (pure_vol o) (law o)
def sections (f : X → ℝ) (hf : Continuous f) : Chiral.Level.Levels (B o) :=
  let := model o
  levels dim4 (pure_vol o) (law o) f hf

omit [T2Space X] [CompactSpace X] in
lemma sqvol (w : Weight X) (a : Mid X) :
    middle w a a = w (only (pair4 (pick a) (pick a))) := by
  let y := w (only (pair4 (pick a) (pick a)))
  change (2:ℚ)⁻¹*(y+y) = y
  ring

lemma neg_diag (a : Mid X) : B (-o) a a = -B o a a := by
  let y := pair4 (pick a) (pick a)
  have h : Matches (-vol o) (-o).label univ :=
    ⟨fun x k => by rw [LinearMap.neg_apply,(law o).stokes _ k,neg_zero],
    fun p i g e => congrArg Neg.neg ((law o).point p i g e)⟩
  have e := coincide (-o) _ h (x := only y) (by rw [d_only,show cob y = 0 from cup_closed a,only_zero])
  rw [show proj 4 (only y) = only y by change only (cut 4 (only y)) = _; rw [cut_only]] at e
  rw [B,B,sqvol,sqvol]
  exact e

lemma by_sq {A : Type} [AddCommGroup A] [Module ℚ A]
    {a b : LinearMap.BilinForm ℚ A} (i : a.IsSymm) (j : b.IsSymm)
    (h : ∀ x, a x x = b x x) : a = b := by
  ext x y
  have l := h (x+y)
  simp only [map_add,LinearMap.add_apply,i.eq y x,j.eq y x,h] at l
  linarith

lemma neg_form : B (-o) = -B o :=
  by_sq (middle_symm _) ⟨fun _ _ => congrArg Neg.neg ((middle_symm _).eq _ _)⟩ (neg_diag o)

end Germ
end
noncomputable section
namespace Germ
open Set Topology Module Chiral.Relative
variable {X E : Type} [TopologicalSpace X]

def sign (u : H4 X) : Label X := fun _ g _ => value u g

lemma represents (u : H4 X) : Matches (value u) (sign u) univ :=
  ⟨value_stokes _,fun _ _ _ _ => rfl⟩

lemma index_as (u : H4 X) [T2Space X] [CompactSpace X]
    (o : Ori X) (e : o.label = sign u) :
    Chiral.Links.signature u = Chiral.Level.total (B o) := by
  apply index_eq
  intro x k
  rw [coincide o (value u) (e.symm ▸ represents u) k]
  change cl 4 (proj 4 x) u = cl 4 x u
  rw [cl_proj]

lemma sign_local (u : H4 X) : Local (sign u) :=
  fun _ => ⟨univ,isOpen_univ,mem_univ _,value u,represents u⟩

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

lemma live [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] (n : finrank ℝ E = 4) {u : H4 X} (h : u ≠ 0) (p : X) :
    ∃ g, ∃ t : Spot p g, sign u p g t ≠ 0 := by
  by_contra! z
  have c := (sign_local u).clopen (four n)
  have e := c.eq_univ ⟨p,funext fun g => funext (z g)⟩
  have k : Gone (value u) univ := by
    intro q _ g t
    have y : sign u q = (fun _ _ => 0) := e.ge (mem_univ q)
    exact congrFun (congrFun y g) t
  apply h
  apply (Module.forall_dual_apply_eq_zero_iff ℚ u).mp
  intro a
  obtain ⟨x,j,rfl⟩ := rep_exists a
  have m := detect n isOpen_univ _ (value_stokes u) k _ j (subset_univ _)
  change cl 4 (proj 4 x) u = 0 at m
  rw [cl_proj] at m
  exact m

lemma orientation [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] (n : finrank ℝ E = 4) {u : H4 X} (h : u ≠ 0) :
    ∃ o : Ori X, o.label = sign u := ⟨⟨four n,_,live n h,sign_local u⟩,rfl⟩

lemma proportional (o : Ori X) (s : Label X) (l : Local s) (p : X) :
    ∃ r : ℚ, ∀ q g e, s q g e = r • o q g e := by
  obtain ⟨U,u,i,w,a⟩ := l p
  obtain ⟨V,v,j,t,b⟩ := (o.chart p).disk u i
  obtain ⟨g,h,k⟩ := b p j
  have m : vol o g ≠ 0 := (law o).nonzero p j k
  let r := w g / vol o g
  have zero : s p = fun y e => r • o p y e := by
    funext x e
    obtain ⟨c,y,z,d⟩ := k x e.closed (e.bound.trans (singleton_subset_iff.mpr j))
    have l₁ := a.stokes _ (d.trans t)
    have l₂ := (law o).stokes y (subset_univ _)
    rw [← z,map_sub,map_smul,sub_eq_zero] at l₁ l₂
    rw [← a.point p i x e,← (law o).point p trivial x e,l₁,l₂]
    simp only [r,smul_eq_mul]
    field_simp
  have clop := (l.sub (Local.smul o.localize r)).clopen o.chart
  have eq := clop.eq_univ ⟨p,by funext y e; exact sub_eq_zero.mpr (congrFun (congrFun zero y) e)⟩
  refine ⟨r,fun q g e => sub_eq_zero.mp ?_⟩
  have k : (fun y e => s q y e - r • o q y e) = fun _ _ => 0 := eq.ge (mem_univ q)
  exact congrFun (congrFun k g) e

end Germ
end
noncomputable section
namespace Germ
open Set Topology Chiral.Relative Chiral.Carrier
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma at_point {q : X} {a : Co X} (h : q ∉ supp a) : a ∈ off foot {q} := by
  rintro _ rfl
  exact not_not.mp h

lemma fiber_sum (π : C(Y,X)) (j : IsLocalHomeomorph π) (x : X)
    (s : Fin 3 → Y) (i : Function.Injective s) (h : π ⁻¹' {x} = range s)
    {g : Co X} (k : Spot x g) (a : Fin 3 → Co Y) (e : ∀ b, Spot (s b) (a b))
    (t : ∀ b, Same (s b) (back π g) (a b)) :
    back π g - ∑ b, a b ∈ off foot univ := by
  intro q _
  by_cases m : q ∈ range s
  · obtain ⟨b,rfl⟩ := m
    have u : ∑ c ∈ Finset.univ.erase b, a c ∈ off foot {s b} := by
      apply Submodule.sum_mem
      intro c r
      exact at_point fun y => (Finset.mem_erase.mp r).1 (i (show s b = s c from (e c).bound y)).symm
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ b),← sub_sub]
    exact (Submodule.sub_mem _ (t b) u) _ rfl
  · have u : ∑ c, a c ∈ off foot {q} :=
      Submodule.sum_mem _ fun c _ => at_point fun y => m ⟨c,(show q = s c from (e c).bound y).symm⟩
    have v : back π g ∈ off foot {q} := by
      apply at_point
      rw [preimage_supp j]
      exact fun y => m (h ▸ (show q ∈ π ⁻¹' {x} from k.bound y))
    exact (Submodule.sub_mem _ v u) q rfl

variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

-- The lifted orientation and the label defined by v are proportional. Split a
-- point class over one fiber into its three lifts. The pushforward fixes the scalar.
lemma pushed (π : C(Y,X)) (j : IsLocalHomeomorph π) (x : X)
    (s : Fin 3 → Y) (i : Function.Injective s) (h : π ⁻¹' {x} = range s)
    {u : H4 X} {v : H4 Y} (o : Ori X) (E : o.label = sign u)
    (p : push4 π v = (3 : ℚ) • u) : (raise j o).label = sign v := by
  obtain ⟨r,t⟩ := proportional (raise j o) (sign v) (sign_local v) (s 0)
  obtain ⟨g,k,b⟩ := o.live x
  have nz : value u g ≠ 0 := by rw [E] at b; exact b
  have m (c) : π (s c) = x := show s c ∈ π ⁻¹' {x} from h.symm ▸ mem_range_self c
  have l (c) : Spot (π (s c)) g := (m c).symm ▸ k
  choose a e w using fun c => down j (l c)
  have f (c) : value v (a c) = r • value u g := by
    have z := raised (f := π) j o (e c) (l c) (w c)
    rw [E] at z
    exact (t (s c) (a c) (e c)).trans (congrArg (r • ·) z)
  obtain ⟨y,_,d₁⟩ := null_acyclic _ (fiber_sum π j x s i h k a e w) (by
    rw [map_sub,map_sum,back,d_pull,k.closed,map_zero]
    simp only [fun c => (e c).closed,Finset.sum_const_zero,sub_zero])
  have z := value_stokes v y (subset_univ _)
  rw [← d₁,map_sub,map_sum,value_nat π v k.closed,p,sub_eq_zero] at z
  change cl 4 g ((3 : ℚ) • u) = _ at z
  erw [map_smul (cl 4 g)] at z
  simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at z
  change 3 * value u g = 3 • (r * value u g) at z
  have R : r = 1 := by
    apply mul_right_cancel₀ nz
    rw [one_mul]
    norm_num [nsmul_eq_mul] at z
    linarith
  funext q y b
  rw [t,R,one_smul]
end Germ
end

noncomputable section
namespace Chiral.Carrier
open Germ Set Topology Module Chiral.Relative Chiral.Links
variable {X Y E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]

lemma index_law (hn : finrank ℝ E = 4) (π : C(Y,X)) (hπ : IsLocalHomeomorph π)
    (x : X) (s : Fin 3 → Y) (hs : Function.Injective s) (h : π ⁻¹' {x} = range s)
    (law : ∀ o : Ori X, Level.total (B (raise hπ o)) = 3 * Level.total (B o))
    {u : H4 X} {v : H4 Y} (hu : u ≠ 0) (push : push4 π v = (3 : ℚ) • u) :
    signature v = 3 * signature u := by
  obtain ⟨o,c⟩ := orientation hn hu
  rw [index_as u o c,index_as v _ (pushed π hπ x s hs h o c push)]
  exact law o
end Chiral.Carrier
end
noncomputable section
namespace Germ
open Set Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X,Y)}

def Packed (X : Type) [TopologicalSpace X] : Submodule ℚ (Co X) where
  carrier := {x | d x = 0 ∧ IsCompact (supp x)}
  zero_mem' := ⟨map_zero _,by rw [supp_null.mpr (Submodule.zero_mem _)]; exact isCompact_empty⟩
  add_mem' {x y} h k := ⟨by rw [map_add,h.1,k.1,add_zero],
    (h.2.union k.2).of_isClosed_subset (supp_closed _) (supp_add x y)⟩
  smul_mem' r x h := ⟨by rw [map_smul,h.1,smul_zero],
    h.2.of_isClosed_subset (supp_closed _) (supp_smul x r)⟩

lemma Placed.unique {x : Co X} {a b : Co Y} (j : IsOpenEmbedding f)
    (k : d a = 0) (l : d b = 0) (p : Placed f x a) (q : Placed f x b) : cl 2 a = cl 2 b := by
  have e := Placed.zero j (p.sub q) (by rw [sub_self]; exact Submodule.zero_mem _)
  obtain ⟨y,_,r⟩ := null_acyclic _ e (by rw [map_sub,k,l,sub_zero])
  rw [← sub_eq_zero,← map_sub,r,cl_d 1]

variable [T2Space Y] [CompactSpace Y] (j : IsOpenEmbedding f)
def extend (x : Packed X) : Co Y := (place_cycle j x.property.2 x.property.1).choose
lemma extends_to (x : Packed X) : d (extend j x) = 0 ∧ Placed f x (extend j x) :=
  (place_cycle j x.property.2 x.property.1).choose_spec

def send : Packed X →ₗ[ℚ] Mid Y where
  toFun x := cl 2 (extend j x)
  map_add' a b := by
    obtain ⟨e,x⟩ := extends_to j a
    obtain ⟨h,y⟩ := extends_to j b
    rw [← map_add]
    apply Placed.unique j (extends_to j (a+b)).1 (by rw [map_add,e,h,add_zero]) (extends_to j _).2
    refine ⟨(supp_add _ _).trans (union_subset x.1 y.1),?_⟩
    rw [map_add,Submodule.coe_add,add_sub_add_comm]
    exact Submodule.add_mem _ x.2 y.2
  map_smul' r a := by
    obtain ⟨e,x⟩ := extends_to j a
    change _ = r • cl 2 (extend j a)
    rw [← map_smul]
    apply Placed.unique j (extends_to j (r • a)).1 (by rw [map_smul,e,smul_zero]) (extends_to j _).2
    refine ⟨(supp_smul _ _).trans x.1,?_⟩
    rw [map_smul,Submodule.coe_smul_of_tower,← smul_sub]
    exact Submodule.smul_mem _ _ x.2

lemma send_range : LinearMap.range (send j) = carried (range f) := by
  ext a
  rw [LinearMap.mem_range,mem_carried]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨e,p⟩ := extends_to j x
    exact ⟨_,e,p.1,rfl⟩
  rintro ⟨y,e,h,rfl⟩
  let x : Packed X := ⟨back f y,by rw [back,d_pull,e,map_zero],
    compact_back j h (supp_closed _).isCompact⟩
  exact ⟨x,Placed.unique j (extends_to j x).1 e (extends_to j x).2
    ⟨h,by change back f y - back f y ∈ _; rw [sub_self]; exact Submodule.zero_mem _⟩⟩

end Germ
end
noncomputable section
namespace Germ
open Set Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space Z] [CompactSpace Z]
    {i : C(X,Y)} {j : C(X,Z)} {a : Ori Y} {b : Ori Z}

lemma shared (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (o : a.comap hi = b.comap hj) {x : Co X} {y : Co Y} {z : Co Z}
    (d₁ : d y = 0) (u : Placed i x y) (v : Placed j x z) :
    vol a (proj 4 y) = vol b (proj 4 z) := by
  obtain ⟨r,q⟩ := retract hj (pure_vol b)
  let w := r.comp (back i)
  have m : Stokes w (range i) := by
    intro t h
    obtain ⟨s,k⟩ := place hj (compact_back hi h (supp_closed _).isCompact)
    change r (back i (d t)) = 0
    erw [← d_pull,q _ _ k.deriv]
    exact (law b).stokes _ (subset_univ _)
  have l : Gone (vol a - w) (range i) := by
    rintro _ ⟨p,rfl⟩ g e
    obtain ⟨t,k,f⟩ := spot_lift hj (e.back (p := p) hi)
    have h : Placed j (back i g) t :=
      ⟨k.bound.trans (singleton_subset_iff.mpr (mem_range_self _)),f⟩
    change vol a g - r (back i g) = 0
    rw [sub_eq_zero,q _ _ h,(law a).point _ trivial _ e,(law b).point _ trivial _ k]
    rw [← a.back hi p g e,o]
    exact raised (f := j) hj.isLocalHomeomorph b _ k (off_le _ (subset_univ _) f)
  have t : Stokes (vol a - w) (range i) := by
    intro g k
    exact sub_eq_zero.mpr (((law a).stokes _ (subset_univ _)).trans (m g k).symm)
  have e := determine a hi.isOpen_range _ t l y d₁ u.1
  change vol a (proj 4 y) - r (back i (proj 4 y)) = 0 at e
  refine (sub_eq_zero.mp e).trans (q _ _ ⟨(v.proj _).1,?_⟩)
  simpa only [sub_sub_sub_cancel_right] using
    Submodule.sub_mem _ (v.proj 4).2 (u.proj 4).2

end Germ
end
noncomputable section
namespace Germ
open Set Topology Module CategoryTheory
open CapHomology CapHomology.Mesh.Universal Chiral Chiral.Relative Chiral.AW
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def square (x : Co X) : Co X := only (pair4 x x)

lemma square_closed {x : Co X} (k : d x = 0) (e : proj 2 x = x) : d (square x) = 0 := by
  let b := ev (cut 2 x)
  have h : (chains (TopCat.of X)).d 3 2 ≫ b = 0 := by
    have m := congrArg ev (cob_cut k 2)
    rw [ev_cob,ev_zero] at m
    exact m
  rw [square,d_only]
  suffices cob (pair4 x x) = 0 by rw [this,only_zero]
  apply ev_inj
  erw [ev_cob,ev_zero,ev_pair x e,← Category.assoc]
  erw [← cap_boundary b h,Category.assoc,h,Limits.comp_zero]

lemma self (w : Weight X) (s : Stokes w univ) {x : Co X} (k : d x = 0) :
    middle w (cl 2 x) (cl 2 x) = w (proj 4 (square (proj 2 x))) := by
  rw [← cl_proj 2 x,s.middle (proj_closed k _) (proj_closed k _),proj_idem]
  let a := pair4 (proj 2 x) (proj 2 x)
  change (2 : ℚ)⁻¹ * (w (only a) + w (only a)) = w (only (cut 4 (only a)))
  rw [cut_only]
  ring

lemma square_near (a b : Co X) {U : Set X} (h : near (a-b) U) :
    near (square a - square b) U := by
  rintro ⟨n,z⟩ hz
  by_cases e : n = 4
  · subst n
    have k : cup (a-b) a z = 0 := pair_zero _ _ (Or.inl h) _ hz
    have l : cup b (a-b) z = 0 := pair_zero _ _ (Or.inr h) _ hz
    rw [map_sub,LinearMap.sub_apply,Pi.sub_apply,sub_eq_zero] at k
    rw [map_sub,Pi.sub_apply,sub_eq_zero] at l
    simpa [square,only,sub_eq_zero] using
      (show pair4 a a z = pair4 b b z from k.trans l)
  · simp [square,only,e]

lemma Placed.square {f : C(X,Y)} {x : Co X} {y : Co Y} (h : Placed f x y) :
    Placed f (Germ.square x) (Germ.square y) := by
  constructor
  · rw [supp_sub]
    intro p i
    obtain ⟨U,o,v⟩ := supp_sub.mp h.1 p i
    refine ⟨U,o,?_⟩
    rintro ⟨n,z⟩ s
    by_cases e : n = 4
    · subst n
      simpa [Germ.square,only] using pair_zero y y (Or.inl v) _ s
    · simp [Germ.square,only,e]
  · have m : back f (Germ.square y) = Germ.square (back f y) := by
      funext ⟨n,z⟩
      change only (pair4 y y) ⟨n,(simplex f).app _ z⟩ = only (pair4 (back f y) (back f y)) ⟨n,z⟩
      by_cases e : n = 4
      · subst n
        simpa [only] using (cup_nat (simplex f) y y z).symm
      · simp [only,e]
    rw [m]
    intro p i
    obtain ⟨U,o,k⟩ := h.2 p i
    exact ⟨U,o,square_near _ _ k⟩

variable {Z : Type} [TopologicalSpace Z] [T2Space X] [LocallyCompactSpace X]
    [T2Space Y] [CompactSpace Y] [T2Space Z] [CompactSpace Z]
    {i : C(X,Y)} {j : C(X,Z)} {a : Ori Y} {b : Ori Z}

-- To compare signatures we need only the square of a common cochain.
lemma same_square (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (o : a.comap hi = b.comap hj) (t : Packed X) :
    B a (send hi t) (send hi t) = B b (send hj t) (send hj t) := by
  obtain ⟨k,h⟩ := extends_to hi t
  obtain ⟨l,v⟩ := extends_to hj t
  change middle (vol a) (cl 2 (extend hi t)) (cl 2 (extend hi t)) =
    middle (vol b) (cl 2 (extend hj t)) (cl 2 (extend hj t))
  rw [self _ (law a).stokes k,self _ (law b).stokes l]
  exact shared hi hj o (square_closed (proj_closed k 2) (proj_idem ..))
    (h.proj 2).square (v.proj 2).square

end Germ
end
noncomputable section
namespace Germ
open Set
variable {X : Type} [TopologicalSpace X]

lemma disjoint_union [CompletelyNormalSpace X] {U V : Set X} (o : IsOpen U) (p : IsOpen V)
    (j : Disjoint U V) : carried (U ∪ V) = carried U ⊔ carried V := by
  refine le_antisymm ?_ (sup_le (carried_mono subset_union_left) (carried_mono subset_union_right))
  intro y h
  obtain ⟨x,e,k,rfl⟩ := mem_carried.mp h
  obtain ⟨a,b,u,v,rfl⟩ := split_base o p k
  rw [map_add,add_eq_zero_iff_eq_neg] at e
  have w : supp (d a) ⊆ V := by
    rw [e,supp_sub]
    exact Submodule.neg_mem _ (supp_sub.mp ((supp_d b).trans v))
  have t : supp (d a) = ∅ := subset_empty_iff.mp
    ((subset_inter ((supp_d a).trans u) w).trans (disjoint_iff_inter_eq_empty.mp j).subset)
  obtain ⟨c,l,r,f⟩ := correct (supp_null.mp t)
  have z : supp (a+b-c) = supp b := supp_same (by
    rw [show a+b-c-b = -(c-a) by abel]
    exact Submodule.neg_mem _ f)
  refine Submodule.mem_sup.mpr ⟨_,mem_carried.mpr ⟨c,l,r ▸ u,rfl⟩,_,
    mem_carried.mpr ⟨a+b-c,?_,z ▸ v,rfl⟩,?_⟩
  · rw [map_sub,map_add,e,l,neg_add_cancel,sub_zero]
  · rw [← map_add,add_sub_cancel]

lemma triple_union [CompletelyNormalSpace X] {U : Fin 3 → Set X}
    (o : ∀ i, IsOpen (U i)) (d : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ⨆ i, carried (U i) = carried (⋃ i, U i) := by
  refine le_antisymm (iSup_le fun i => carried_mono (subset_iUnion U i)) ?_
  have h : (⋃ i, U i) = U 0 ∪ (U 1 ∪ U 2) := by
    refine Subset.antisymm (iUnion_subset fun i => ?_)
      (union_subset (subset_iUnion _ _) (union_subset (subset_iUnion _ _) (subset_iUnion _ _)))
    fin_cases i
    · exact subset_union_left
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  rw [h,disjoint_union (o 0) ((o 1).union (o 2))
    (disjoint_union_right.mpr ⟨d 0 1 (by decide),d 0 2 (by decide)⟩),
    disjoint_union (o 1) (o 2) (d 1 2 (by decide))]
  exact sup_le (le_iSup (fun i => carried (U i)) 0) (sup_le (le_iSup (fun i => carried (U i)) 1) (le_iSup (fun i => carried (U i)) 2))

end Germ
end
noncomputable section
open Module Topology TopologicalSpace

namespace Germ.Ori
lemma pointwise {M : Type} [TopologicalSpace M] {a b : Ori M} (h : ∀ p, a p = b p) : a = b :=
  Ori.ext fun p x t => congrFun (congrFun (h p) x) t
end Germ.Ori

-- The orientation gives a local four-dimensional model. The signatures below
-- use its rational middle pairing, also on the pieces of the cuts.
namespace Chiral.Carrier
variable {M N U : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace U] [T2Space U]
  [LocallyCompactSpace U] (o : Germ.Ori M) (w : Germ.Ori N)

lemma flip (S : Set M) :
    Level.sig (Germ.B (-o)) (Germ.carried S) =
      -Level.sig (Germ.B o) (Germ.carried S) := by
  rw [Germ.neg_form,Level.sig_neg]

lemma single {i : C(U,M)} (hi : IsOpenEmbedding i) {j : C(U,N)} (hj : IsOpenEmbedding j)
    (or : w.comap hj = o.comap hi) :
    Level.sig (Germ.B w) (Germ.carried (Set.range j)) =
      Level.sig (Germ.B o) (Germ.carried (Set.range i)) := by
  have := Germ.fin o
  have := Germ.fin w
  rw [← Germ.send_range hi,← Germ.send_range hj]
  exact Level.twin _ _ _ _ (Germ.same_square hj hi or)

lemma triple {i : C(U,M)} (hi : IsOpenEmbedding i) {j : Fin 3 → C(U,N)}
    (hj : ∀ r, IsOpenEmbedding (j r)) (or : ∀ r, w.comap (hj r) = o.comap hi)
    (dis : ∀ r s, r ≠ s → Disjoint (Set.range (j r)) (Set.range (j s))) :
    Level.sig (Germ.B w) (Germ.carried (⋃ r, Set.range (j r))) =
      3 * Level.sig (Germ.B o) (Germ.carried (Set.range i)) := by
  have := Germ.fin o
  have := Germ.fin w
  refine Level.thrice _ _ (Germ.send hi) (fun r => Germ.send (hj r)) (Germ.send_range hi)
    ?_ (fun r => Germ.same_square (hj r) hi (or r)) ?_
  · let := Germ.model w
    have := ChartedSpace.secondCountable_of_sigmaCompact Germ.Ball N
    simp_rw [Germ.send_range]
    exact Germ.triple_union (fun r => (hj r).isOpen_range) dis
  · intro r s rs x y
    exact Germ.apart (Germ.pure_vol w) (Germ.law w).stokes (dis r s rs)
      ((Germ.send_range (hj r)).le ⟨x,rfl⟩) ((Germ.send_range (hj s)).le ⟨y,rfl⟩)
end Chiral.Carrier
end
noncomputable section
namespace TopologicalSpace.Opens
variable {X : Type*} [TopologicalSpace X]
instance instLocallyCompactSpace [LocallyCompactSpace X] (U : Opens X) : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace
end TopologicalSpace.Opens
open Topology
namespace IsLocalHomeomorph
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
section Prod
variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]
lemma prodMap {f : X → Y} {g : Z → W} (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  refine IsLocalHomeomorph.mk _ fun p ↦ ?_
  obtain ⟨e, he, rfl⟩ := hf p.1
  obtain ⟨e', he', rfl⟩ := hg p.2
  exact ⟨e.prod e', ⟨he, he'⟩, fun _ _ ↦ rfl⟩
end Prod
lemma _root_.TauCeti.isLocalHomeomorph_of_discreteTopology {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y] {f : X → Y} :
    IsLocalHomeomorph f :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x ↦
    ⟨{x}, (isOpen_discrete _).mem_nhds rfl, .of_continuous_injective_isOpenMap
      continuous_of_discreteTopology (Function.injective_of_subsingleton _)
      fun _ _ ↦ isOpen_discrete _⟩
end IsLocalHomeomorph
namespace Chiral.Carrier
open Module TopologicalSpace Topology
section Roots
lemma primitive : IsPrimitiveRoot (Circle.exp (2 * Real.pi / 3)) 3 := by
  apply IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) ?_ Circle.coe_injective
  have := Complex.isPrimitiveRoot_exp 3 (by decide)
  convert this using 1
  change Complex.exp _ = _
  push_cast
  ring_nf
lemma roots {z w : Circle} (h : z ^ 3 = w ^ 3) :
    ∃ r : Fin 3, z = Circle.exp (2 * Real.pi / 3) ^ (r : ℕ) * w := by
  have one : (z / w) ^ 3 = 1 := by rw [div_pow, h, div_self']
  have prim := primitive.map_of_injective (f := Circle.coeHom) Circle.coe_injective
  obtain ⟨r, hr, e⟩ := prim.eq_pow_of_pow_eq_one (ξ := Circle.coeHom (z / w))
    (by rw [← map_pow, one, map_one])
  refine ⟨⟨r, hr⟩, ?_⟩
  rw [← map_pow] at e
  rw [show Circle.exp (2 * Real.pi / 3) ^ r = z / w from Circle.coe_injective e, div_mul_cancel]
lemma distinct {r s : Fin 3} {w : Circle}
    (h : Circle.exp (2 * Real.pi / 3) ^ (r : ℕ) * w = Circle.exp (2 * Real.pi / 3) ^ (s : ℕ) * w) :
    r = s :=
  Fin.ext (primitive.pow_inj r.2 s.2 (mul_right_cancel h))
lemma slit {z : Circle} (h : -1 < (z : ℂ).re) : (z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply, hc.2] at this
  nlinarith [hc.1]
lemma cube (z : Circle) : Circle.exp (Complex.arg z / 3) ^ 3 = z := by
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  convert Circle.exp_arg z using 2
  push_cast
  ring
lemma lift {X : Type} [TopologicalSpace X] (f : C(X, Circle)) (h : ∀ x, -1 < (f x : ℂ).re) :
    ∃ r : C(X, Circle), ∀ x, r x ^ 3 = f x := by
  refine ⟨⟨fun x ↦ Circle.exp (Complex.arg (f x) / 3), ?_⟩, fun x ↦ cube _⟩
  refine Circle.exp.continuous.comp (Continuous.div_const ?_ _)
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (slit (h x)))
    (continuous_subtypeVal.comp f.continuous).continuousAt
lemma lift' {X : Type} [TopologicalSpace X] (f : C(X, Circle)) (h : ∀ x, (f x : ℂ).re < 1) :
    ∃ r : C(X, Circle), ∀ x, r x ^ 3 = f x := by
  have two : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have neg (z : Circle) : ((Circle.exp Real.pi * z : Circle) : ℂ) = -z := by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  obtain ⟨r, hr⟩ := lift (f := ⟨fun x ↦ Circle.exp Real.pi * f x,
    continuous_const.mul f.continuous⟩) fun x ↦ by
      change -1 < ((Circle.exp Real.pi * f x : Circle) : ℂ).re
      rw [neg, Complex.neg_re]
      linarith [h x]
  refine ⟨⟨fun x ↦ Circle.exp Real.pi * r x, continuous_const.mul r.continuous⟩, fun x ↦ ?_⟩
  change (Circle.exp Real.pi * r x) ^ 3 = f x
  rw [mul_pow, hr]
  change Circle.exp Real.pi ^ 3 * (Circle.exp Real.pi * f x) = f x
  have four : Circle.exp Real.pi ^ 3 * Circle.exp Real.pi = 1 := by
    rw [pow_succ, pow_two, two, one_mul, two]
  rw [← mul_assoc, four, one_mul]
end Roots
variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  (o : Germ.Ori M) (w : Germ.Ori N)
structure Cube (θ : C(M, Circle)) (π : C(N, M)) (φ : C(N, Circle)) : Prop where
  root : ∀ y, φ y ^ 3 = θ (π y)
  inj : ∀ y z, π y = π z → φ y = φ z → y = z
  all : ∀ x z, z ^ 3 = θ x → ∃ y, π y = x ∧ φ y = z
def Lifted (π : C(N, M)) : Prop :=
  ∀ (U : Opens M) (s : C(U, N)) (hs : IsOpenEmbedding s), (∀ x, π (s x) = x) →
    w.comap hs = o.comap U.isOpenEmbedding'
variable {θ : C(M, Circle)} {π : C(N, M)} {φ : C(N, Circle)}
omit [CompactSpace M] [T2Space N] in
lemma pieces (c : Cube θ π φ) (U : Opens M) (ρ : C(U, Circle))
    (hρ : ∀ x, ρ x ^ 3 = θ x) :
    ∃ j : Fin 3 → C(U, N), (∀ r, IsOpenEmbedding (j r)) ∧ (∀ r x, π (j r x) = x) ∧
      (∀ r s, r ≠ s → Disjoint (Set.range (j r)) (Set.range (j s))) ∧
      ⋃ r, Set.range (j r) = π ⁻¹' U := by
  let a (r : Fin 3) : Circle := Circle.exp (2 * Real.pi / 3) ^ (r : ℕ)
  have ha (r) : a r ^ 3 = 1 := by
    rw [← pow_mul, mul_comm (r : ℕ), pow_mul, primitive.pow_eq_one, one_pow]
  have ex (r : Fin 3) (x : U) : ∃ y, π y = x ∧ φ y = a r * ρ x :=
    c.all x _ (by rw [mul_pow, ha, one_mul, hρ])
  choose g gp gf using ex
  have emb : IsClosedEmbedding fun y ↦ (π y, φ y) :=
    (π.continuous.prodMk φ.continuous).isClosedEmbedding fun y z h ↦
      c.inj y z (congrArg Prod.fst h) (congrArg Prod.snd h)
  have cg (r) : Continuous (g r) := by
    rw [emb.isInducing.continuous_iff]
    have : (fun y ↦ (π y, φ y)) ∘ g r = fun x : U ↦ ((x : M), a r * ρ x) :=
      funext fun x ↦ Prod.ext (gp r x) (gf r x)
    rw [this]
    exact continuous_subtypeVal.prodMk (continuous_const.mul ρ.continuous)
  have im (r) (y : N) (hy : π y ∈ U) : y ∈ Set.range (g r) ↔ φ y = a r * ρ ⟨π y, hy⟩ := by
    constructor
    · rintro ⟨x, rfl⟩
      rw [gf]
      congr 2
      exact Subtype.ext (gp r x).symm
    · intro h
      exact ⟨⟨π y, hy⟩, c.inj _ _ (gp r _) ((gf r _).trans h.symm)⟩
  have up (r) (y : N) (hy : y ∈ Set.range (g r)) : π y ∈ U := by
    obtain ⟨x, rfl⟩ := hy
    exact (gp r x).symm ▸ x.2
  have some (y : N) (hy : π y ∈ U) : ∃ r, y ∈ Set.range (g r) := by
    obtain ⟨r, hr⟩ := roots (z := φ y) (w := ρ ⟨π y, hy⟩) (by rw [c.root, hρ])
    exact ⟨r, (im r y hy).2 hr⟩
  have dis (r s) (rs : r ≠ s) : Disjoint (Set.range (g r)) (Set.range (g s)) := by
    refine Set.disjoint_left.2 fun y hr hs ↦ rs ?_
    exact distinct (((im r y (up r y hr)).1 hr).symm.trans ((im s y (up r y hr)).1 hs))
  have opn (r) : IsOpen (Set.range (g r)) := by
    have ho : IsOpen (π ⁻¹' (U : Set M)) := U.isOpen.preimage π.continuous
    have hs (s : Fin 3) : IsOpen {y : π ⁻¹' (U : Set M) | φ y ≠ a s * ρ ⟨π y, y.2⟩} :=
      isOpen_ne_fun (φ.continuous.comp continuous_subtypeVal)
        (continuous_const.mul (ρ.continuous.comp
          ((π.continuous.comp continuous_subtypeVal).subtype_mk _)))
    have hall : IsOpen (⋂ s ∈ {s : Fin 3 | s ≠ r},
        {y : π ⁻¹' (U : Set M) | φ y ≠ a s * ρ ⟨π y, y.2⟩}) :=
      (Set.toFinite _).isOpen_biInter fun s _ ↦ hs s
    convert ho.isOpenMap_subtypeVal _ hall using 1
    ext y
    constructor
    · intro hy
      refine ⟨⟨y, up r y hy⟩, Set.mem_iInter₂.2 fun s hs e ↦ ?_, rfl⟩
      exact Set.disjoint_left.1 (dis s r hs) ((im s y (up r y hy)).2 e) hy
    · rintro ⟨⟨y, hy⟩, h, rfl⟩
      obtain ⟨s, hs⟩ := some y hy
      by_cases e : s = r
      · exact e ▸ hs
      · exact absurd ((im s y hy).1 hs) (Set.mem_iInter₂.1 h s e)
  refine ⟨fun r ↦ ⟨g r, cg r⟩, fun r ↦ ⟨?_, opn r⟩, gp, dis, ?_⟩
  · refine IsEmbedding.of_comp (cg r) π.continuous ?_
    exact (funext (gp r) : π ∘ g r = Subtype.val) ▸ IsEmbedding.subtypeVal
  · ext y
    exact ⟨fun h ↦ by obtain ⟨r, hr⟩ := Set.mem_iUnion.1 h; exact up r y hr,
      fun h ↦ Set.mem_iUnion.2 (some y h)⟩
lemma triples (c : Cube θ π φ) (l : Lifted o w π) (U : Opens M)
    (ρ : C(U, Circle)) (hρ : ∀ x, ρ x ^ 3 = θ x) :
    Chiral.Level.sig (Germ.B w) (Germ.carried (π ⁻¹' U)) =
      3 * Chiral.Level.sig (Germ.B o) (Germ.carried (U : Set M)) := by
  obtain ⟨j, hj, sec, dis, all⟩ := pieces c U ρ hρ
  have := triple o w (i := ⟨Subtype.val, continuous_subtypeVal⟩) U.isOpenEmbedding' hj
    (fun r ↦ l U (j r) (hj r) (sec r)) dis
  rw [all] at this
  convert this using 4
  exact Subtype.range_val.symm
lemma circle (c : Cube θ π φ) (l : Lifted o w π) :
    Chiral.Level.total (Germ.B w) = 3 * Chiral.Level.total (Germ.B o) := by
  have := Germ.fin o
  have := Germ.fin w
  let f : M → ℝ := fun x ↦ (θ x : ℂ).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_subtypeVal.comp θ.continuous)
  refine Chiral.Level.circle (Germ.middle_symm (Germ.vol o)) (Germ.reg o)
    (Germ.sections o f hf) (Germ.middle_symm (Germ.vol w)) (Germ.reg w)
    (Germ.sections w (f ∘ π) (hf.comp π.continuous)) (a := -1) (b := 1) (by norm_num) ?_ ?_
  · intro t lt _
    obtain ⟨ρ, hρ⟩ := lift (θ.comp ⟨Subtype.val, continuous_subtypeVal⟩ : C({x | t < f x}, Circle))
      fun x ↦ lt.trans x.2
    exact triples o w c l ⟨{x | t < f x}, isOpen_lt continuous_const hf⟩ ρ hρ
  · intro t _ lt
    obtain ⟨ρ, hρ⟩ := lift' (θ.comp ⟨Subtype.val, continuous_subtypeVal⟩ : C({x | f x < t}, Circle))
      fun x ↦ lt_trans x.2 lt
    exact triples o w c l ⟨{x | f x < t}, isOpen_lt hf continuous_const⟩ ρ hρ

lemma raise_lifted {M N : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace N] [T2Space N]
    {π : C(N, M)} (hπ : IsLocalHomeomorph π) (o : Germ.Ori M) :
    Lifted o (raise hπ o) π := by
  intro U s hs h
  have e : π ∘ s = (Subtype.val : U → M) := funext h
  rw [raise_comap hπ o hs (e ▸ U.isOpenEmbedding')]
  exact o.comap_congr _ _ e
end Chiral.Carrier
end
noncomputable section
namespace Chiral.Carrier
open Topology Metric RealInnerProductSpace
variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace Y]
structure Soft (𝒜 : (V → Y) → V → Prop) : Prop where
  emb : ∀ {q u}, 𝒜 q u → ∃ e : OpenPartialHomeomorph V Y, u ∈ e.source ∧
    ∀ x ∈ e.source, e x = q x ∧ 𝒜 q x
  join : ∀ {q u q' u'}, 𝒜 q u → 𝒜 q' u' → q u = q' u' →
    ∃ g : V → V, ContDiffAt ℝ 1 g u ∧ g u = u' ∧ ∀ᶠ x in 𝓝 u, q' (g x) = q x
variable {𝒜 : (V → Y) → V → Prop} {v : Y → W}
omit [FiniteDimensional ℝ V] in
lemma Soft.cont (A : Soft 𝒜) {q : V → Y} {u : V} (h : 𝒜 q u) : ContinuousAt q u := by
  obtain ⟨e, hu, he⟩ := A.emb h
  refine (e.continuousAt hu).congr ?_
  filter_upwards [e.open_source.mem_nhds hu] with x hx using (he x hx).1
/-- A local translation in the first coordinate of a submersion chart. -/
lemma shift_exists {f : V → W} {u : V} (h : ContDiffAt ℝ 1 f u)
    (s : Function.Surjective (fderiv ℝ f u)) :
    ∃ L : V × W → V, ContDiffAt ℝ 1 L (u, 0) ∧
      (∀ᶠ x in 𝓝 u, L (x, 0) = x) ∧ ∀ᶠ p in 𝓝 (u, (0 : W)), f (L p) = f p.1 + p.2 := by
  let hc := (fderiv ℝ f u).ker_closedComplemented_of_finiteDimensional_range
  let D : ImplicitFunctionData ℝ V W (fderiv ℝ f u).ker := {
    leftFun := f
    leftDeriv := fderiv ℝ f u
    rightFun := fun x => hc.choose (x - u)
    rightDeriv := hc.choose
    pt := u
    hasStrictFDerivAt_leftFun := h.hasStrictFDerivAt_fderiv one_ne_zero
    hasStrictFDerivAt_rightFun := hc.choose.comp_hasStrictFDerivAt ((hasStrictFDerivAt_id u).sub_const u)
    range_leftDeriv := LinearMap.range_eq_top.2 s
    range_rightDeriv := LinearMap.range_eq_of_proj hc.choose_spec
    isCompl_ker := LinearMap.isCompl_of_proj hc.choose_spec }
  let e := D.toOpenPartialHomeomorph
  let r (p : V × W) := (f p.1 + p.2, D.rightFun p.1)
  have e₀ : u ∈ e.source := D.pt_mem_toOpenPartialHomeomorph_source
  have r₀ (x) : r (x, 0) = e x := by
    rw [show e x = (f x, D.rightFun x) from D.toOpenPartialHomeomorph_apply x]
    exact Prod.ext (add_zero _) rfl
  have dr : ContDiffAt ℝ 1 D.rightFun u :=
    hc.choose.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  have d : ContDiffAt ℝ 1 r (u, 0) :=
    ((h.comp _ contDiffAt_fst).add contDiffAt_snd).prodMk (dr.comp _ contDiffAt_fst)
  have de : ContDiffAt ℝ 1 e.symm (e u)  := by
    have de := ImplicitFunctionData.contDiffAt_implicitFunction (φ := D) h dr one_ne_zero
    have he : D.implicitFunction.uncurry = e.symm := funext fun p => D.implicitFunction_apply
    rw [he, ← D.toOpenPartialHomeomorph_coe] at de
    exact de
  refine ⟨e.symm ∘ r, ContDiffAt.comp _ (by rwa [r₀]) d, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds e₀] with x hx
    exact (congrArg e.symm (r₀ x)).trans (e.left_inv hx)
  · filter_upwards [d.continuousAt.eventually_mem
      (e.open_target.mem_nhds ((r₀ u).symm ▸ e.map_source e₀))] with p hp
    have he := e.right_inv hp
    rw [show e (e.symm (r p)) = (f (e.symm (r p)), D.rightFun (e.symm (r p))) from
      D.toOpenPartialHomeomorph_apply _] at he
    exact congrArg Prod.fst he
/-- In each chart the increase in the normal coordinate is a nonnegative multiple
of the requested displacement, strictly positive on the indicated part of the zero set. -/
def Move (v : Y → W) (q : V → Y) (u : V) (T : Y × W → Y) (F : Set Y) : Prop :=
  ∃ (G : V × W → V) (b : V × W → ℝ), ContDiffAt ℝ 1 G (u, 0) ∧ ContDiffAt ℝ 1 b (u, 0) ∧
    (∀ᶠ x in 𝓝 u, G (x, 0) = x) ∧ (∀ᶠ p in 𝓝 (u, (0 : W)), q (G p) = T (q p.1, p.2)) ∧
    (∀ᶠ p in 𝓝 (u, (0 : W)), v (q (G p)) = v (q p.1) + b p • p.2) ∧
    0 ≤ b (u, 0) ∧ (q u ∈ F → 0 < b (u, 0))
variable {q : V → Y} {u : V} {T T' : Y × W → Y} {F F' : Set Y}
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [TopologicalSpace Y] in
lemma Move.stay (h : ∀ᶠ p in 𝓝 (u, (0 : W)), T (q p.1, p.2) = q p.1) (out : q u ∉ F) :
    Move v q u T F :=
  ⟨Prod.fst, fun _ ↦ 0, contDiffAt_fst, contDiffAt_const, .of_forall fun _ ↦ rfl,
    h.mono fun _ e ↦ e.symm, .of_forall fun _ ↦ by simp, le_rfl, fun k ↦ (out k).elim⟩
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [TopologicalSpace Y] in
lemma Move.comp (h : Move v q u T F) (h' : Move v q u T' F') :
    Move v q u (fun p ↦ T' (T p, p.2)) (F ∪ F') := by
  obtain ⟨G, b, dg, db, g₀, g, e, hn, hp⟩ := h
  obtain ⟨K, c, dk, dc, k₀, k, e', hn', hp'⟩ := h'
  let j (p : V × W) := (G p, p.2)
  have dj : ContDiffAt ℝ 1 j (u, 0) := dg.prodMk contDiffAt_snd
  have j₀ : j (u, 0) = (u, 0) := Prod.ext g₀.self_of_nhds rfl
  have t : Filter.Tendsto j (𝓝 (u, 0)) (𝓝 (u, 0)) := by simpa [j₀] using dj.continuousAt.tendsto
  refine ⟨K ∘ j, b + c ∘ j, .comp _ (by rwa [j₀]) dj, db.add (.comp _ (by rwa [j₀]) dj),
    ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [g₀, k₀] with x a d
    simp only [Function.comp_apply, j, a, d]
  · filter_upwards [g, t.eventually k] with p a d
    exact d.trans (congrArg (fun x ↦ T' (x, p.2)) a)
  · filter_upwards [e, t.eventually e'] with p a d
    exact d.trans (by rw [a, Pi.add_apply, Function.comp_apply, add_smul, add_assoc])
  · simpa only [Pi.add_apply, Function.comp_apply, j₀] using add_nonneg hn hn'
  · simp only [Pi.add_apply, Function.comp_apply, j₀]
    exact fun h ↦ h.elim (fun a ↦ add_pos_of_pos_of_nonneg (hp a) hn')
      fun a ↦ add_pos_of_nonneg_of_pos hn (hp' a)
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
lemma Move.change (A : Soft 𝒜) {q' : V → Y} {u' : V} (h : Move v q u T F)
    (a : 𝒜 q u) (a' : 𝒜 q' u') (e : q' u' = q u) : Move v q' u' T F := by
  obtain ⟨G, b, dg, db, g₀, g, f, hn, hp⟩ := h
  obtain ⟨l, dl, l₀, left⟩ := A.join a' a e
  obtain ⟨r, dr, r₀, right⟩ := A.join a a' e.symm
  let j (p : V × W) := (l p.1, p.2)
  have dj : ContDiffAt ℝ 1 j (u', 0) := (dl.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have j₀ : j (u', 0) = (u, 0) := Prod.ext l₀ rfl
  have t : Filter.Tendsto j (𝓝 (u', 0)) (𝓝 (u, 0)) := j₀ ▸ dj.continuousAt.tendsto
  have dG : ContDiffAt ℝ 1 (G ∘ j) (u', 0) := .comp _ (by rwa [j₀]) dj
  have eq : (G ∘ j) (u', 0) = u := by rw [Function.comp_apply, j₀, g₀.self_of_nhds]
  have G₀ : ∀ᶠ p in 𝓝 (u', (0 : W)), q' (r (G (j p))) = q (G (j p)) :=
    (eq ▸ dG.continuousAt.tendsto : Filter.Tendsto _ _ (𝓝 u)).eventually right
  have L := (continuous_fst.tendsto (u', (0 : W))).eventually left
  refine ⟨r ∘ G ∘ j, b ∘ j, .comp _ (by rwa [eq]) dG, .comp _ (by rwa [j₀]) dj,
    ?_, ?_, ?_, by rwa [Function.comp_apply, j₀], by rwa [e, Function.comp_apply, j₀]⟩
  · obtain ⟨e', eu', he'⟩ := A.emb a'
    have tl : Filter.Tendsto l (𝓝 u') (𝓝 u) := l₀ ▸ dl.continuousAt.tendsto
    have tr : Filter.Tendsto r (𝓝 u) (𝓝 u') := r₀ ▸ dr.continuousAt.tendsto
    have n := e'.open_source.mem_nhds eu'
    filter_upwards [n, (tr.comp tl).eventually_mem n, left, tl.eventually right, tl.eventually g₀]
      with x h₁ h₂ h₃ h₄ h₅
    change r (G (l x, 0)) = x
    rw [h₅]
    exact e'.injOn h₂ h₁ (by rw [(he' _ h₂).1, (he' _ h₁).1, Function.comp_apply, h₄, h₃])
  · filter_upwards [G₀, t.eventually g, L] with p x y z
    exact x.trans (y.trans (congrArg (fun a ↦ T (a, p.2)) z))
  · filter_upwards [G₀, t.eventually f, L] with p x y z
    exact (congrArg v x).trans (y.trans (by change v (q (l p.1)) + _ = _; rw [z]; rfl))
lemma basic_move [T2Space Y] (A : Soft 𝒜) (a : 𝒜 q u)
    (h : ContDiffAt ℝ 1 (v ∘ q) u) (s : Function.Surjective (fderiv ℝ (v ∘ q) u)) :
    ∃ N ∈ 𝓝 (q u), ∃ T : Y × W → Y, ∀ q u, 𝒜 q u → Move v q u T N := by
  classical
  obtain ⟨L, dl, init, set⟩ := shift_exists h s
  obtain ⟨e, eu, he⟩ := A.emb a
  have t := (continuous_id.prodMk (continuous_const (y := (0 : W)))).tendsto u
  have inc : ∀ᶠ x in 𝓝 u, x ∈ e.source := e.open_source.mem_nhds eu
  have good := inc.and
    ((t.eventually (dl.eventually (by simp))).and
      ((eventually_eventually_nhds.2 init).and (t.eventually (eventually_eventually_nhds.2 set))))
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff_ball.1 good
  let β : ContDiffBump u := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let N := e '' ball u (r / 2)
  let K := e '' closedBall u (r / 2)
  have ins : closedBall u (r / 2) ⊆ ball u r := closedBall_subset_ball (by linarith)
  have cl : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn.mono fun x hx ↦ (sub x (ins hx)).1)).isClosed
  let j (p : V × W) := (p.1, β p.1 • p.2)
  let T (p : Y × W) := if p.1 ∈ K then q (L (j (e.symm p.1, p.2))) else p.1
  refine ⟨N, ?_, T, fun q' u' a' ↦ ?_⟩
  · rw [← (he u eu).1, ← e.map_nhds_eq eu]
    exact Filter.image_mem_map (ball_mem_nhds _ (by positivity))
  by_cases hk : q' u' ∈ K
  · obtain ⟨x, hx, ex⟩ := hk
    obtain ⟨xe, d, i, f⟩ := sub x (ins hx)
    refine Move.change A ?_ (he x xe).2 a' (ex.symm.trans (he x xe).1)
    have j₀ (y : V) : j (y, 0) = (y, 0) := by simp [j]
    have dj : ContDiffAt ℝ 1 j (x, 0) := contDiffAt_fst.prodMk
      ((β.contDiffAt.comp _ contDiffAt_fst).smul contDiffAt_snd)
    refine ⟨L ∘ j, fun p ↦ β p.1, .comp _ (by rw [j₀]; exact d) dj, β.contDiffAt.comp _ contDiffAt_fst,
      ?_, ?_, ?_, β.nonneg, ?_⟩
    · filter_upwards [i] with y hy using (congrArg L (j₀ y)).trans hy
    · have k := (continuous_fst.tendsto (x, (0 : W))).eventually
        (Filter.Eventually.and (show ∀ᶠ y in 𝓝 x, y ∈ e.source from e.open_source.mem_nhds xe) i)
      filter_upwards [k] with p ⟨h₁, h₂⟩
      change q (L (j p)) = T (q p.1, p.2)
      dsimp only [T]
      split
      · rw [← (he _ h₁).1, e.left_inv h₁]
      · rename_i out
        have b : β p.1 = 0 := β.zero_of_le_dist (not_lt.1 fun lt ↦
          out ⟨_, ball_subset_closedBall (mem_ball.2 lt), (he _ h₁).1⟩)
        simp only [j, b, zero_smul, h₂]
    · exact (show Filter.Tendsto j (𝓝 (x, 0)) (𝓝 (x, 0)) from
        by simpa only [j₀] using dj.continuousAt.tendsto).eventually f
    · rintro ⟨y, hy, eq⟩
      obtain rfl : y = x := e.injOn (sub y (ins (ball_subset_closedBall hy))).1 xe
        (eq.trans (he _ xe).1.symm)
      exact β.pos_of_mem_ball hy
  · refine Move.stay ?_ fun ⟨y, hy, ey⟩ ↦ hk ⟨y, ball_subset_closedBall hy, ey⟩
    filter_upwards [((A.cont a').comp (x := (u', (0 : W))) continuousAt_fst).eventually_mem
      (cl.isOpen_compl.mem_nhds hk)] with p hp using ite_eq_right hp
lemma exists_move [T2Space Y] (A : Soft 𝒜) (hF : IsCompact F)
    (sub : ∀ y ∈ F, ∃ q u, 𝒜 q u ∧ q u = y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u)) :
    ∃ T : Y × W → Y, ∀ q u, 𝒜 q u → Move v q u T F := by
  refine hF.induction_on (p := fun F ↦ ∃ T : Y × W → Y, ∀ q u, 𝒜 q u → Move v q u T F) ?_ ?_ ?_ ?_
  · exact ⟨Prod.fst, fun _ _ _ ↦ Move.stay (.of_forall fun _ ↦ rfl) (by simp)⟩
  · rintro S S' le ⟨T, h⟩
    refine ⟨T, fun q u a ↦ ?_⟩
    obtain ⟨G, b, d, e, i, g, f, n, p⟩ := h q u a
    exact ⟨G, b, d, e, i, g, f, n, fun x ↦ p (le x)⟩
  · rintro S S' ⟨T, h⟩ ⟨T', h'⟩
    exact ⟨_, fun q u a ↦ (h q u a).comp (h' q u a)⟩
  · intro y hy
    obtain ⟨q, u, a, rfl, c, d⟩ := sub y hy
    obtain ⟨N, hN, k⟩ := basic_move A a c d
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, k⟩
end Chiral.Carrier
namespace Chiral.Carrier
open Topology
section Defs
variable {M N V P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev flop := Germ.mirror
structure Wall (κ : P × ℝ → M) (A B : Set M) : Prop where
  emb : IsOpenEmbedding κ
  openA : IsOpen A
  openB : IsOpen B
  apart : Disjoint A B
  all : ∀ x, x ∈ A ∨ x ∈ B ∨ ∃ p, κ (p, 0) = x
  neg : ∀ p t, t < 0 → κ (p, t) ∈ A
  pos : ∀ p t, 0 < t → κ (p, t) ∈ B
def Sheets (π : C(N, M)) (U : Set M) : Prop :=
  ∃ s : M → N, ContinuousOn s U ∧ ∀ x ∈ U, π (s x) = x
structure Turns (π : C(N, M)) (σ : Fin 3 → N → N) : Prop where
  cont : ∀ j, Continuous (σ j)
  foot : ∀ j y, π (σ j y) = π y
  all : ∀ y x, π y = π x → ∃ j, σ j y = x
  one : ∀ i j y, σ i y = σ j y → i = j
def Fits (𝒜 : (V → M) → V → Prop) (φ : M → M) (x : M) : Prop :=
  ∃ q u q' u', ∃ g : V → V, 𝒜 q u ∧ q u = x ∧ 𝒜 q' u' ∧ q' u' = φ x ∧ ContDiffAt ℝ 1 g u ∧
    g u = u' ∧ ∀ᶠ t in 𝓝 u, q' (g t) = φ (q t)
def turnover (κ : P × ℝ → M) (x : M) : M := by
  classical exact if k : ∃ q, κ q = x then κ (flop P k.choose) else x
structure Side (π : C(N, M)) (κ : P × ℝ → M) (B : Set M) (σ : Fin 3 → N → N) (ω : ℂ)
    (𝒜 : (V → M) → V → Prop) (z w : C(N, ℂ)) (v : M → ℂ) : Prop where
  soft : Soft 𝒜
  surj : Function.Surjective π
  turns : Turns π σ
  root : IsPrimitiveRoot ω 3
  turn_z : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y
  turn_w : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y
  quot : ∀ y, v (π y) = z y / w y
  reg : ∀ y, (π y ∈ B ∨ ∃ p, κ (p, 0) = π y) → z y = 0 → w y ≠ 0 →
    ∃ q u, 𝒜 q u ∧ q u = π y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u)
  wall : ∀ y p, κ (p, 0) = π y → z y = 0 → w y ≠ 0 ∧
    ∀ᶠ x in 𝓝 (π y), Fits 𝒜 (turnover κ) x ∧ v (turnover κ x) = v x
  twin : ∀ y, π y ∈ B → z y = 0 → w y = 0 → ∃ (q : V → M) (u : V) (l : V → N), 𝒜 q u ∧
    l u = y ∧ (∀ᶠ t in 𝓝 u, ContinuousAt l t ∧ π (l t) = q t) ∧
    ContDiffAt ℝ 1 (fun t ↦ (z (l t), w (l t))) u ∧
    Function.Bijective (fderiv ℝ (fun t ↦ (z (l t), w (l t))) u)
end Defs
lemma turnover_apply {M P : Type} [TopologicalSpace P] {κ : P × ℝ → M}
    (i : Function.Injective κ) (q : P × ℝ) : turnover κ (κ q) = κ (flop P q) := by
  have k : ∃ q', κ q' = κ q := ⟨q, rfl⟩
  rw [turnover, dite_eq_left k, i k.choose_spec]
end Chiral.Carrier
namespace Chiral.Carrier
open Module Topology TopologicalSpace TauCeti
section Glue
open Sum
variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
def paired (i : C → A) (j : C → B) : A ⊕ B → A ⊕ B → Prop
  | inl a, inl a' => a = a'
  | inr b, inr b' => b = b'
  | inl a, inr b => ∃ c, i c = a ∧ j c = b
  | inr b, inl a => ∃ c, i c = a ∧ j c = b
variable {i : C → A} {j : C → B}
def glueSetoid (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) : Setoid (A ⊕ B) where
  r := paired i j
  iseqv := by
    refine ⟨fun x ↦ by cases x <;> rfl, ?_, ?_⟩
    · intro x y
      cases x <;> cases y <;> simp only [paired] <;> grind
    · intro x y z
      have a := hi.injective
      have b := hj.injective
      cases x <;> cases y <;> cases z <;> simp only [paired] <;>
        grind [Function.Injective]
lemma glue_pair (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) :
    ∃ (K : Type) (_ : TopologicalSpace K) (a : A → K) (b : B → K),
      IsOpenEmbedding a ∧ IsOpenEmbedding b ∧ (∀ x y, a x = b y ↔ ∃ c, i c = x ∧ j c = y) ∧
      ∀ k, (∃ x, a x = k) ∨ ∃ y, b y = k := by
  let S := glueSetoid hi hj
  let q := Quotient.mk S
  let a := q ∘ inl
  let b := q ∘ inr
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have ha : Function.Injective a := fun _ _ e ↦ Quotient.exact e
  have hb : Function.Injective b := fun _ _ e ↦ Quotient.exact e
  have h (x y) : a x = b y ↔ ∃ c, i c = x ∧ j c = y := Quotient.eq
  refine ⟨Quotient S, inferInstance, a, b,
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.continuous.comp continuous_inl) ha ?_,
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.continuous.comp continuous_inr) hb ?_,
    h, ?_⟩
  · intro U hU
    rw [hq.isOpen_preimage.symm, isOpen_sum_iff]
    change IsOpen (a ⁻¹' (a '' U)) ∧ IsOpen (b ⁻¹' (a '' U))
    rw [Set.preimage_image_eq _ ha]
    refine ⟨hU, ?_⟩
    convert hj.isOpenMap _ (hU.preimage hi.continuous) using 1
    ext y
    simp only [Set.mem_preimage, Set.mem_image, h]
    grind
  · intro U hU
    rw [hq.isOpen_preimage.symm, isOpen_sum_iff]
    change IsOpen (a ⁻¹' (b '' U)) ∧ IsOpen (b ⁻¹' (b '' U))
    rw [Set.preimage_image_eq _ hb]
    refine ⟨?_, hU⟩
    convert hi.isOpenMap _ (hU.preimage hj.continuous) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    grind
  · intro k
    obtain ⟨x | y, rfl⟩ := hq.surjective k
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
lemma stacked {i : Fin 3 → C → A} (hi : ∀ r, IsOpenEmbedding (i r))
    (sep : ∀ r t x y, i r x = i t y → r = t) :
    IsOpenEmbedding fun p : C × Fin 3 ↦ i p.2 p.1 := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_right.2 fun r ↦ (hi r).continuous) ?_ ?_
  · rintro ⟨x,r⟩ ⟨y,t⟩ e
    obtain rfl := sep _ _ _ _ e
    exact Prod.ext ((hi _).injective e) rfl
  · intro U hU
    have : (fun p : C × Fin 3 ↦ i p.2 p.1) '' U = ⋃ r, i r '' {x | (x,r) ∈ U} := by
      ext
      simp only [Set.mem_iUnion, Set.mem_image, Prod.exists, Set.mem_ofPred_eq]
      exact exists_comm
    rw [this]
    exact isOpen_iUnion fun r ↦ (hi r).isOpenMap _ (hU.preimage (by fun_prop))
end Glue
variable {M : Type} [TopologicalSpace M]
lemma fst_local : IsLocalHomeomorph (Prod.fst : M × Fin 3 → M) :=
  (Homeomorph.prodPUnit M).isLocalHomeomorph.comp
    (IsLocalHomeomorph.prodMap (IsOpenEmbedding.id.isLocalHomeomorph)
      (show IsLocalHomeomorph fun _ : Fin 3 ↦ PUnit.unit.{1} from
        TauCeti.isLocalHomeomorph_of_discreteTopology))
lemma slot_open' {A : Type} [TopologicalSpace A] (r : Fin 3) :
    IsOpenEmbedding fun x : A ↦ (x, r) :=
  fst_local.isOpenEmbedding_of_comp (f := fun x : A ↦ (x, r)) IsOpenEmbedding.id (by fun_prop)
lemma patch {A B K Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace K]
    [TopologicalSpace Z] {i : A → K} {j : Fin 3 → B → K}
    (hi : IsOpenEmbedding i) (hj : ∀ r, IsOpenEmbedding (j r))
    (sep : ∀ r t x y, j r x = j t y → r = t)
    (all : ∀ k, (∃ a, i a = k) ∨ ∃ b : B × Fin 3, j b.2 b.1 = k)
    {f : A → Z} {g : Fin 3 → B → Z} (hf : Continuous f) (hg : ∀ r, Continuous (g r))
    (agree : ∀ a r b, i a = j r b → f a = g r b) :
    ∃ s : C(K, Z), (∀ a, s (i a) = f a) ∧ ∀ r b, s (j r b) = g r b := by
  have h (k) : ∃ z, (∀ a, i a = k → z = f a) ∧ (∀ r b, j r b = k → z = g r b) := by
    obtain ⟨a, rfl⟩ | ⟨⟨b,r⟩, rfl⟩ := all k
    · exact ⟨f a, fun _ e ↦ congrArg f (hi.injective e.symm), fun r b e ↦ agree _ _ _ e.symm⟩
    · refine ⟨g r b, fun _ e ↦ (agree _ _ _ e).symm, fun t c e ↦ ?_⟩
      obtain rfl := sep t r c b e
      exact congrArg (g _) ((hj _).injective e.symm)
  choose s h₁ h₂ using h
  have sf (a) := h₁ _ a rfl
  have sg (r b) := h₂ _ r b rfl
  refine ⟨⟨s, continuous_iff_continuousAt.2 fun k ↦ ?_⟩, sf, sg⟩
  obtain ⟨a, rfl⟩ | ⟨⟨b,r⟩, rfl⟩ := all k
  · rw [← hi.continuousAt_iff, show s ∘ i = f from funext sf]
    exact hf.continuousAt
  · change ContinuousAt s (j r b)
    rw [← (hj r).continuousAt_iff, show s ∘ j r = g r from funext (sg r)]
    exact (hg r).continuousAt
section Assembly
open TauCeti
variable {A B K : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace K]
  [T2Space A] [T2Space B]
lemma height_space {a : A → K} {b : B → K} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (F : C(K, ℝ)) {l r t : ℝ} (lt : l < t) (tr : t < r)
    (left : ∀ k, l < F k → ∃ x, a x = k) (right : ∀ k, F k < r → ∃ y, b y = k)
    (ca : IsCompact {x | t ≤ F (a x)}) (cb : IsCompact {y | F (b y) ≤ t}) :
    T2Space K ∧ CompactSpace K := by
  have sep {X : Type} [TopologicalSpace X] [T2Space X] {i : X → K} (hi : IsOpenEmbedding i)
      {x y} (e : i x ≠ i y) : ∃ U V, IsOpen U ∧ IsOpen V ∧ i x ∈ U ∧ i y ∈ V ∧ Disjoint U V := by
    obtain ⟨U,V,o,p,u,v,d⟩ := t2_separation (mt (congrArg i) e)
    exact ⟨_, _, hi.isOpenMap _ o, hi.isOpenMap _ p, Set.mem_image_of_mem i u, Set.mem_image_of_mem i v,
      Set.disjoint_image_of_injective hi.injective d⟩
  constructor
  · refine ⟨fun x y e ↦ ?_⟩
    by_cases h : F x = F y
    · rcases le_total t (F x) with p | p
      · obtain ⟨u, rfl⟩ := left x (lt.trans_le p)
        obtain ⟨v, rfl⟩ := left y (by linarith)
        exact sep ha e
      · obtain ⟨u, rfl⟩ := right x (p.trans_lt tr)
        obtain ⟨v, rfl⟩ := right y (by linarith)
        exact sep hb e
    obtain ⟨U,V,o,p,u,v,d⟩ := t2_separation h
    exact ⟨_, _, o.preimage F.continuous, p.preimage F.continuous, u, v, d.preimage _⟩
  · refine ⟨((ca.image ha.continuous).union (cb.image hb.continuous)).of_isClosed_subset
      isClosed_univ fun k _ ↦ ?_⟩
    rcases le_total t (F k) with h | h
    · obtain ⟨x, rfl⟩ := left k (lt.trans_le h)
      exact Or.inl ⟨x, h, rfl⟩
    · obtain ⟨x, rfl⟩ := right k (h.trans_lt tr)
      exact Or.inr ⟨x, h, rfl⟩
-- Glue one piece to three disjoint copies of a second piece, with compatible
-- heights and matching orientations on the overlap.
structure Assembly (f₀ : A → ℝ) (g : B → ℝ) (l r : ℝ) (v : Germ.Ori A)
    (w : Germ.Ori B) (K : Type) [TopologicalSpace K] [T2Space K] where
  a : C(A,K)
  b : Fin 3 → C(B,K)
  ha : IsOpenEmbedding a
  hb : ∀ r, IsOpenEmbedding (b r)
  one : ∀ r s x y, b r x = b s y → r = s
  f : C(K, ℝ)
  fa : ∀ x, f (a x) = f₀ x
  fb : ∀ r y, f (b r y) = g y
  left : ∀ k, l < f k → ∃ x, a x = k
  right : ∀ k, f k < r → ∃ i y, b i y = k
  u : Germ.Ori K
  ua : u.comap ha = v
  ub : ∀ i, u.comap (hb i) = w
lemma assemble {W : Type} [TopologicalSpace W] [T2Space W]
    {i : Fin 3 → W → A} {j : W → B} (hi : ∀ r, IsOpenEmbedding (i r)) (hj : IsOpenEmbedding j)
    (sep : ∀ r s x y, i r x = i s y → r = s)
    (v : Germ.Ori A) (w : Germ.Ori B)
    (or : ∀ r, v.comap (hi r) = w.comap hj)
    {f : A → ℝ} {g : B → ℝ} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ r x, f (i r x) = g (j x)) {l r t : ℝ} (lt : l < t) (tr : t < r)
    (lo : ∀ x, f x < r → ∃ k y, i k y = x) (up : ∀ x, l < g x → ∃ y, j y = x)
    (ca : IsCompact {x | t ≤ f x}) (cb : IsCompact {x | g x ≤ t}) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (G : Assembly f g l r v w K),
      ∀ x k y, G.a x = G.b k y ↔ ∃ p, i k p = x ∧ j p = y := by
  obtain ⟨K, _, a, b, ha, hb, glue, all⟩ := glue_pair (stacked hi sep) (hj.prodMap
    (IsOpenEmbedding.id (X := Fin 3)))
  let c (k : Fin 3) (x : B) := b (x,k)
  have hc (k) : IsOpenEmbedding (c k) := hb.comp (slot_open' k)
  have one (k m x y) (h : c k x = c m y) : k = m := congrArg Prod.snd (hb.injective h)
  have cross (x k y) : a x = c k y ↔ ∃ p, i k p = x ∧ j p = y := by
    rw [show c k y = b (y,k) from rfl, glue]
    simp [Prod.exists]
  obtain ⟨F, fa, fb⟩ := patch ha hc one all cf (g := fun _ ↦ g) (fun _ ↦ cg)
    fun x k y e ↦ by obtain ⟨z, rfl, rfl⟩ := (cross x k y).1 e; exact eq k z
  have left (z) (h : l < F z) : ∃ x, a x = z := by
    obtain h | ⟨⟨y,k⟩, rfl⟩ := all z
    · exact h
    · obtain ⟨x, rfl⟩ := up y ((fb k y) ▸ h)
      exact ⟨i k x, (cross _ _ _).2 ⟨x, rfl, rfl⟩⟩
  have right (z) (h : F z < r) : ∃ y, b y = z := by
    obtain ⟨x, rfl⟩ | h := all z
    · obtain ⟨k, y, rfl⟩ := lo x ((fa x) ▸ h)
      exact ⟨(j y,k), ((cross _ _ _).2 ⟨y, rfl, rfl⟩).symm⟩
    · exact h
  have fb' (y) : F (b y) = g y.1 := fb _ _
  obtain ⟨tk, ck⟩ := height_space ha hb F lt tr left right
    (by simpa only [fa] using ca) (by
      convert cb.prod (isCompact_univ (X := Fin 3)) using 1
      ext
      simp [fb'])
  let u := raise (fst_local (M := B)) w
  obtain ⟨o, oa, ob⟩ := Germ.joint ha hb all v u fun x ⟨y,k⟩ e ↦ by
    obtain ⟨p, rfl, rfl⟩ := (cross x k y).1 e
    have h : IsOpenEmbedding fun x ↦ (j x,k) := (slot_open' k).comp hj
    exact Germ.overlap ha hb v u (hi k) h (funext fun z ↦ (cross _ k _).2 ⟨z,rfl,rfl⟩)
      ((or k).trans (raise_comap fst_local w h hj).symm) p e
  refine ⟨K, inferInstance, tk, ck,
    ⟨⟨a,ha.continuous⟩, fun k ↦ ⟨c k,(hc k).continuous⟩, ha, hc, one, F, fa, fb, left, ?_, o, oa, ?_⟩,
    cross⟩
  · intro z h
    obtain ⟨⟨x,k⟩, e⟩ := right z h
    exact ⟨k,x,e⟩
  · intro k
    refine (o.comap_comap hb (slot_open' k)).symm.trans ?_
    rw [ob]
    refine (raise_comap fst_local w (slot_open' k) IsOpenEmbedding.id).trans ?_
    exact w.comap_id
end Assembly
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology
section Opens
variable {X : Type} [TopologicalSpace X]
def upper (f : C(X, ℝ)) (t : ℝ) : Opens X := ⟨{x | t < f x}, isOpen_lt continuous_const f.continuous⟩
def lower (f : C(X, ℝ)) (t : ℝ) : Opens X := ⟨{x | f x < t}, isOpen_lt f.continuous continuous_const⟩
def within (U : Opens X) : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
lemma within_open (U : Opens X) : IsOpenEmbedding (within U) := U.isOpenEmbedding'
lemma within_range (U : Opens X) : Set.range (within U) = U := Subtype.range_val
def nest {U V : Opens X} (i : U ≤ V) : C(U, V) := ⟨Set.inclusion i, continuous_inclusion i⟩
lemma nest_open {U V : Opens X} (i : U ≤ V) : IsOpenEmbedding (nest i) :=
  Opens.isOpenEmbedding_of_le i
lemma upper_mono (f : C(X, ℝ)) {s t : ℝ} (h : s ≤ t) : upper f t ≤ upper f s :=
  fun _ hx ↦ lt_of_le_of_lt h hx
end Opens
variable {M N K : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [TopologicalSpace K] [T2Space K] [CompactSpace K]
  {π : C(N, M)}
structure Flat (h : C(M, ℝ)) (π : C(N, M)) (s : Fin 3 → M → N) : Prop where
  cont : ∀ r, ContinuousOn (s r) {x | h x < 1}
  sec : ∀ r x, h x < 1 → π (s r x) = x
  one : ∀ r t x, h x < 1 → s r x = s t x → r = t
  all : ∀ y, h (π y) < 1 → ∃ r, s r (π y) = y
abbrev Model (hπ : IsLocalHomeomorph π) (o : Germ.Ori M)
    (h : C(M, ℝ)) (K : Type) [TopologicalSpace K] [T2Space K] :=
  Assembly (fun y : upper (h.comp π) (-1) ↦ h (π y)) (fun x : upper h (-1) ↦ -h x)
    (-1) 1 ((raise hπ o).comap (within_open _)) ((-o).comap (within_open _)) K
section Flat
variable (o : Germ.Ori M)
  {h : C(M, ℝ)} {s : Fin 3 → M → N}
lemma Flat.over (F : Flat h π s) (hπ : IsLocalHomeomorph π)
    (U : Opens M) (hU : U ≤ lower h 1) :
    Chiral.Level.sig (Germ.B (raise hπ o)) (Germ.carried (π ⁻¹' U)) =
      3 * Chiral.Level.sig (Germ.B o) (Germ.carried (U : Set M)) := by
  have lt (x : U) : h x < 1 := hU x.2
  let j (r : Fin 3) : C(U, N) := ⟨fun x ↦ s r x,
    (F.cont r).comp_continuous continuous_subtypeVal lt⟩
  have pj (r) : π ∘ j r = within U := funext fun x ↦ F.sec r x (lt x)
  have hj (r) : IsOpenEmbedding (j r) :=
    hπ.isOpenEmbedding_of_comp (pj r ▸ within_open U) (j r).continuous
  have := triple o (raise hπ o) (i := within U) (within_open U) hj
    (fun r ↦ (raise_comap hπ o (hj r) (pj r ▸ within_open U)).trans (o.comap_congr _ _ (pj r)))
    (by
      intro r t rt
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have e : (y : M) = x := (congrFun (pj t) y).symm.trans
        ((congrArg π hy).trans (congrFun (pj r) x))
      have hy : s t y = s r x := hy
      rw [e] at hy
      exact rt (F.one r t x (lt x) hy.symm))
  have all : ⋃ r, Set.range (j r) = π ⁻¹' U := by
    ext y
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, x, rfl⟩
      change π (j r x) ∈ U
      rw [show π (j r x) = x from congrFun (pj r) x]
      exact x.2
    · intro hy
      obtain ⟨r, hr⟩ := F.all y (hU hy)
      exact ⟨r, ⟨π y, hy⟩, hr⟩
  rw [all, within_range] at this
  exact this
lemma Flat.low (F : Flat h π s) (hπ : IsLocalHomeomorph π) {t : ℝ}
    (ht : t ≤ 1) :
    Chiral.Level.sig (Germ.B (raise hπ o))
        (Germ.carried {y | h (π y) < t}) =
      3 * Chiral.Level.sig (Germ.B o) (Germ.carried {x | h x < t}) :=
  F.over o hπ (lower h t) fun _ hx ↦ lt_of_lt_of_le hx ht
end Flat
namespace Model
variable {hπ : IsLocalHomeomorph π} {o : Germ.Ori M}
  {h : C(M, ℝ)} (G : Model hπ o h K)
omit [CompactSpace M] in
lemma high {t : ℝ} (ht : -1 ≤ t) :
    Chiral.Level.sig (Germ.B G.u) (Germ.carried {k | t < G.f k}) =
      Chiral.Level.sig (Germ.B (raise hπ o))
        (Germ.carried {y | t < h (π y)}) := by
  let U := upper (h.comp π) t
  let i := nest (upper_mono (h.comp π) ht)
  have hj : IsOpenEmbedding (G.a.comp i) := G.ha.comp (nest_open _)
  have or : G.u.comap hj = (raise hπ o).comap (within_open U) := by
    rw [← G.u.comap_comap_of_comp_eq G.ha (nest_open (upper_mono (h.comp π) ht)) hj rfl, G.ua]
    exact (raise hπ o).comap_comap_of_comp_eq _ _ _ rfl
  have := single (raise hπ o) G.u (within_open U) hj or
  have all : Set.range (G.a.comp i) = {k | t < G.f k} := by
    ext k
    constructor
    · rintro ⟨y, rfl⟩
      exact lt_of_lt_of_eq y.2 (G.fa (i y)).symm
    · intro hk
      obtain ⟨y, rfl⟩ := G.left k (lt_of_le_of_lt ht hk)
      exact ⟨⟨y, lt_of_lt_of_eq hk (G.fa y)⟩, rfl⟩
  rw [within_range, all] at this
  exact this
omit [CompactSpace N] in
lemma low {t : ℝ} (ht : t ≤ 1) :
    Chiral.Level.sig (Germ.B G.u) (Germ.carried {k | G.f k < t}) =
      3 * -Chiral.Level.sig (Germ.B o) (Germ.carried {x | -t < h x}) := by
  let U := upper h (-t)
  have le : U ≤ upper h (-1) := upper_mono h (neg_le_neg ht)
  have hj (r) : IsOpenEmbedding ((G.b r).comp (nest le)) := (G.hb r).comp (nest_open _)
  have or (r) : G.u.comap (hj r) = (-o).comap (within_open U) := by
    rw [← G.u.comap_comap_of_comp_eq (G.hb r) (nest_open le) (hj r) rfl, G.ub]
    exact (-o).comap_comap_of_comp_eq _ _ _ rfl
  have := triple (-o) G.u (within_open U) hj or (by
    intro r s rs
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact rs (G.one _ _ _ _ hy).symm)
  have all : ⋃ r, Set.range ((G.b r).comp (nest le)) = {k | G.f k < t} := by
    ext k
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, x, rfl⟩
      exact lt_of_eq_of_lt (G.fb r _) (neg_lt.1 x.2)
    · intro hk
      obtain ⟨r, x, rfl⟩ := G.right k (lt_of_lt_of_le hk ht)
      have hk : G.f (G.b r x) < t := hk
      rw [G.fb] at hk
      exact ⟨r, ⟨x, neg_lt.1 hk⟩, rfl⟩
  rw [within_range, flip, all] at this
  exact this
end Model
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology
variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  {π : C(N, M)}
def collar (h : C(M, ℝ)) : Opens M := upper h (-1) ⊓ lower h 1
structure Mirror (h : C(M, ℝ)) (o : Germ.Ori M) (ρ : M → M) : Prop where
  cont : ContinuousOn ρ (collar h)
  odd : ∀ x ∈ collar h, h (ρ x) = -h x
  inv : ∀ x ∈ collar h, ρ (ρ x) = x
  fix : ∀ x, h x = 0 → ρ x = x
  rev : ∀ e : IsOpenEmbedding fun x : collar h ↦ ρ x,
    o.comap e = (-o).comap (within_open (collar h))
section Pieces
variable {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma Flat.lift (F : Flat h π s) (hπ : IsLocalHomeomorph π) (r : Fin 3) :
    IsOpenEmbedding fun x : lower h 1 ↦ s r x := by
  have e : π ∘ (fun x : lower h 1 ↦ s r x) = within (lower h 1) := funext fun x ↦ F.sec r x x.2
  exact hπ.isOpenEmbedding_of_comp (e ▸ within_open _)
    ((F.cont r).comp_continuous continuous_subtypeVal fun x ↦ x.2)
def Flat.name (F : Flat h π s) (y : N) : Fin 3 :=
  if hy : h (π y) < 1 then (F.all y hy).choose else 0
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma Flat.name_spec (F : Flat h π s) {y : N} (hy : h (π y) < 1) : s (F.name y) (π y) = y := by
  rw [Flat.name, dite_eq_left hy]
  exact (F.all y hy).choose_spec
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma Flat.name_eq (F : Flat h π s) {x : M} (hx : h x < 1) (r : Fin 3) : F.name (s r x) = r := by
  have e := F.sec r x hx
  have hy : h (π (s r x)) < 1 := e.symm ▸ hx
  have := F.name_spec hy
  rw [e] at this
  exact F.one _ _ x hx this
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma Flat.name_cont (F : Flat h π s) (hπ : IsLocalHomeomorph π) :
    ContinuousOn F.name {y | h (π y) < 1} := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  have near : Set.range (fun x : lower h 1 ↦ s (F.name y) x) ∈ 𝓝 y :=
    (F.lift hπ _).isOpen_range.mem_nhds ⟨⟨π y, hy⟩, F.name_spec hy⟩
  refine continuousAt_const.congr (Filter.eventually_of_mem near ?_ : ∀ᶠ z in 𝓝 y, F.name y = F.name z)
  rintro _ ⟨x, rfl⟩
  exact (F.name_eq x.2 _).symm
variable {o : Germ.Ori M}
omit [CompactSpace M] in
lemma Mirror.maps (Q : Mirror h o ρ) {x : M} (hx : x ∈ collar h) : ρ x ∈ collar h := by
  have := Q.odd x hx
  constructor
  · change -1 < h (ρ x)
    rw [this]
    exact neg_lt_neg hx.2
  · change h (ρ x) < 1
    rw [this]
    exact neg_lt.1 hx.1
omit [CompactSpace M] in
lemma Mirror.embeds (Q : Mirror h o ρ) : IsOpenEmbedding fun x : collar h ↦ ρ x := by
  let e : collar h ≃ₜ collar h :=
    { toFun x := ⟨ρ x, Q.maps x.2⟩
      invFun x := ⟨ρ x, Q.maps x.2⟩
      left_inv x := Subtype.ext (Q.inv x x.2)
      right_inv x := Subtype.ext (Q.inv x x.2)
      continuous_toFun := (Q.cont.comp_continuous continuous_subtypeVal fun x ↦ x.2).subtype_mk _
      continuous_invFun := (Q.cont.comp_continuous continuous_subtypeVal fun x ↦ x.2).subtype_mk _ }
  exact (within_open _).comp e.isOpenEmbedding
lemma build_meet (F : Flat h π s) (hπ : IsLocalHomeomorph π) (Q : Mirror h o ρ) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (G : Model hπ o h K),
      ∀ y r x, G.a y = G.b r x → h x < 1 ∧ (y : N) = s r (ρ x) := by
  let A := upper (h.comp π) (-1)
  let B := upper h (-1)
  let j : collar h → B := nest (show collar h ≤ B from inf_le_left)
  have hj : IsOpenEmbedding j := nest_open _
  have sec (r) (x : collar h) : π (s r (ρ x)) = ρ x := F.sec _ _ (Q.maps x.2).2
  let i (r) (x : collar h) : A := ⟨s r (ρ x), by
    change -1 < h (π _)
    rw [sec]
    exact (Q.maps x.2).1⟩
  have cont (r) : Continuous (i r) :=
    ((F.cont r).comp_continuous Q.embeds.continuous fun x ↦ (Q.maps x.2).2).subtype_mk _
  have hs (r) : π ∘ within A ∘ i r = fun x : collar h ↦ ρ x := funext (sec r)
  have he (r) : IsOpenEmbedding (π ∘ within A ∘ i r) := (hs r) ▸ Q.embeds
  have ho (r) : IsOpenEmbedding (i r) :=
    (hπ.comp (within_open A).isLocalHomeomorph).isOpenEmbedding_of_comp (he r) (cont r)
  have sep (r t x y) (e : i r x = i t y) : r = t := by
    have k : ρ x = ρ y := (sec r x).symm.trans ((congrArg (fun z : A ↦ π z) e).trans (sec t y))
    obtain rfl := Q.embeds.injective k
    exact F.one _ _ _ (Q.maps x.2).2 (congrArg Subtype.val e)
  let u := (raise hπ o).comap (within_open A)
  let v := (-o).comap (within_open B)
  have agree (r) : u.comap (ho r) = v.comap hj := by
    refine ((raise hπ o).comap_comap (within_open _) _).trans ?_
    refine (raise_comap hπ o _ (he r)).trans ?_
    refine (o.comap_congr _ Q.embeds (hs r)).trans ((Q.rev _).trans ?_)
    exact ((-o).comap_comap_of_comp_eq (within_open B) hj (within_open (collar h)) rfl).symm
  have compact {X : Type} [TopologicalSpace X] [CompactSpace X] (g : C(X, ℝ)) :
      IsCompact {x : upper g (-1) | 0 ≤ g x} := by
    rw [Subtype.isCompact_iff]
    convert (isClosed_le (continuous_const (y := (0 : ℝ))) g.continuous).isCompact using 1
    ext x
    exact ⟨fun ⟨_, a, b⟩ ↦ b ▸ a, fun a ↦ ⟨⟨x, show -1 < g x from neg_one_lt_zero.trans_le a⟩, a, rfl⟩⟩
  have eq (r) (x : collar h) : h (π (i r x)) = -h (j x) := by
    change h (π (s _ _)) = _
    rw [sec]
    exact Q.odd _ x.2
  have lo (x : A) (hx : h (π x) < 1) : ∃ k y, i k y = x := by
    have m : π x ∈ collar h := ⟨x.2, hx⟩
    refine ⟨F.name x, ⟨ρ (π x), Q.maps m⟩, Subtype.ext ?_⟩
    change s _ (ρ (ρ (π x))) = _
    rw [Q.inv _ m, F.name_spec hx]
  obtain ⟨K, _, _, _, G, meet⟩ := assemble ho hj sep u v agree
    (f := fun x : A ↦ h (π x)) (g := fun x : B ↦ -h x) (by fun_prop) (by fun_prop) eq
    neg_one_lt_zero zero_lt_one lo
    (fun x hx ↦ ⟨⟨x, x.2, neg_lt_neg_iff.1 hx⟩, rfl⟩)
    (compact (h.comp π)) (by simpa using compact h)
  refine ⟨K, inferInstance, inferInstance, inferInstance, G, fun y r x e ↦ ?_⟩
  obtain ⟨p, rfl, rfl⟩ := (meet _ _ _).1 e
  exact ⟨p.2.2, rfl⟩
end Pieces
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology
section Law
variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  {π : C(N, M)} {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
  {o : Germ.Ori M}
def fold (h : C(M, ℝ)) (ρ : M → M) (x : M) : M := if 0 ≤ h x then x else ρ x
def fold' (F : Flat h π s) (ρ : M → M) (y : N) : N :=
  if 0 ≤ h (π y) then y else s (F.name y) (ρ (π y))
omit [CompactSpace M] in
lemma fold_cont (Q : Mirror h o ρ) : ContinuousOn (fold h ρ) (upper h (-1)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_if_le (f := fun _ : upper h (-1) ↦ (0 : ℝ)) (g := fun x ↦ h x)
    (f' := fun x ↦ (x : M)) (g' := fun x ↦ ρ x) continuous_const
    (h.continuous.comp continuous_subtypeVal) continuous_subtypeVal.continuousOn ?_ ?_
  · exact Q.cont.comp continuous_subtypeVal.continuousOn fun x hx ↦
      ⟨x.2, show h x < 1 from lt_of_le_of_lt hx one_pos⟩
  · exact fun x hx ↦ (Q.fix x hx.symm).symm
omit [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma fold'_foot (F : Flat h π s) (Q : Mirror h o ρ) {y : N} (hy : -1 < h (π y)) :
    π (fold' F ρ y) = fold h ρ (π y) := by
  rw [fold, fold']
  split_ifs with c
  · rfl
  · exact F.sec _ _ (Q.maps ⟨hy, (lt_of_not_ge c).trans one_pos⟩).2
omit [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma fold'_cont (F : Flat h π s) (hπ : IsLocalHomeomorph π) (Q : Mirror h o ρ) :
    ContinuousOn (fold' F ρ) {y | -1 < h (π y)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_if_le (f := fun _ : {y | -1 < h (π y)} ↦ (0 : ℝ)) (g := fun y ↦ h (π y))
    (f' := fun y ↦ (y : N)) (g' := fun y ↦ s (F.name y) (ρ (π y))) continuous_const
    ((h.comp π).continuous.comp continuous_subtypeVal) continuous_subtypeVal.continuousOn ?_ ?_
  · have a : Continuous (fun q : lower h 1 × Fin 3 ↦ s q.2 q.1) :=
      continuous_prod_of_discrete_right.2 fun r ↦ (F.lift hπ r).continuous
    let L := {y : N | π y ∈ collar h}
    have key : ContinuousOn (fun y ↦ s (F.name y) (ρ (π y))) L := by
      rw [continuousOn_iff_continuous_domRestrict]
      have c : Continuous fun y : L ↦ ρ (π y) :=
        Q.cont.comp_continuous (π.continuous.comp continuous_subtypeVal) fun y ↦ y.2
      exact a.comp ((c.subtype_mk (p := fun x ↦ h x < 1) fun y ↦ (Q.maps y.2).2).prodMk
        ((F.name_cont hπ).comp_continuous continuous_subtypeVal fun y ↦ y.2.2))
    exact key.comp continuous_subtypeVal.continuousOn fun y hy ↦
      ⟨y.2, show h (π y) < 1 from lt_of_le_of_lt hy one_pos⟩
  · intro y hy
    rw [Q.fix _ hy.symm]
    exact (F.name_spec (hy.symm.trans_lt one_pos)).symm
omit [CompactSpace M] in
lemma fold_even (Q : Mirror h o ρ) {x : M} (hx : x ∈ collar h) :
    fold h ρ (ρ x) = fold h ρ x := by
  have e := Q.odd x hx
  rcases lt_trichotomy (h x) 0 with c | c | c
  · rw [fold, fold, ite_eq_left (by linarith), ite_eq_right (by linarith)]
  · rw [Q.fix x c]
  · rw [fold, fold, ite_eq_right (by linarith), ite_eq_left c.le, Q.inv x hx]
end Law
section Statement
variable {M N P : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace P] [T2Space P]
  {π : C(N, M)}
variable {κ : P × ℝ → M} {A B : Set M}
omit [CompactSpace M] [T2Space P] in
lemma Wall.height [CompactSpace P] (W : Wall κ A B) :
    ∃ h : C(M, ℝ), (∀ p t, -1 < t → t < 1 → h (κ (p, t)) = t) ∧
      (∀ x ∈ collar h, ∃ p t, -1 < t ∧ t < 1 ∧ κ (p, t) = x) ∧
      (∀ x, h x < 1 → x ∈ A ∪ Set.range κ) ∧ (∀ x, 0 ≤ h x → x ∈ B ∨ ∃ p, κ (p, 0) = x) := by
  classical
  let g (x : M) : ℝ := if x ∈ B then 1 else -1
  have gd (x : M) : g x = if x ∈ B then 1 else -1 := rfl
  let f := Function.extend κ (fun q ↦ max (-1) (min 1 q.2)) g
  have val (q : P × ℝ) : f (κ q) = max (-1) (min 1 q.2) := W.emb.injective.extend_apply _ _ q
  let C := κ '' (Set.univ ×ˢ Set.Icc (-1) 1)
  have hC : IsClosed C := ((isCompact_univ.prod isCompact_Icc).image W.emb.continuous).isClosed
  have sign {x : M} (hx : x ∉ C) : f x = g x := by
    by_cases hx' : x ∈ Set.range κ
    · obtain ⟨⟨p,t⟩, rfl⟩ := hx'
      have b : t < -1 ∨ 1 < t := by
        by_contra! k
        exact hx ⟨(p,t), ⟨trivial, k⟩, rfl⟩
      rw [val]
      rcases b with b | b
      · have n : κ (p,t) ∉ B := fun h ↦ Set.disjoint_left.1 W.apart (W.neg p t (by linarith)) h
        simp [g, n, min_eq_right (show t ≤ 1 by linarith), max_eq_left b.le]
      · simp [g, W.pos p t (by linarith : 0 < t), min_eq_left b.le]
    · exact Function.extend_apply' _ _ _ hx'
  have off {x : M} (h : x ∉ Set.range κ) : f x = g x :=
    sign fun ⟨p,_,e⟩ ↦ h ⟨p,e⟩
  have cont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases k : x ∈ Set.range κ
    · obtain ⟨q, rfl⟩ := k
      rw [← W.emb.continuousAt_iff, show f ∘ κ = _ from funext val]
      fun_prop
    have m := hC.isOpen_compl.mem_nhds (show x ∉ C from fun ⟨p,_,e⟩ ↦ k ⟨p,e⟩)
    rcases W.all x with a | b | ⟨p,e⟩
    · refine (continuousAt_const (y := -1)).congr ?_
      filter_upwards [W.openA.mem_nhds a, m] with y ay my
      rw [sign my, gd, ite_eq_right (fun by' ↦ Set.disjoint_left.1 W.apart ay by')]
    · refine (continuousAt_const (y := 1)).congr ?_
      filter_upwards [W.openB.mem_nhds b, m] with y by' my
      rw [sign my, gd, ite_eq_left by']
    · exact absurd ⟨_,e⟩ k
  refine ⟨⟨f,cont⟩, fun p t a b ↦ (val _).trans ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [min_eq_right b.le, max_eq_right a.le]
  · have a : -1 < f x := hx.1
    have b : f x < 1 := hx.2
    by_cases k : x ∈ Set.range κ
    · obtain ⟨⟨p,t⟩, rfl⟩ := k
      simp only [val, lt_max_iff, max_lt_iff, min_lt_iff, lt_min_iff, lt_self_iff_false,
        false_or] at a b
      exact ⟨p, t, a.2, b.2, rfl⟩
    · rw [off k, gd] at a b
      split_ifs at a b <;> linarith
  · by_cases k : x ∈ Set.range κ
    · exact .inr k
    change f x < 1 at hx
    rw [off k, gd] at hx
    rcases W.all x with a | b | ⟨p,e⟩
    · exact .inl a
    · simp [b] at hx
    · exact absurd ⟨_,e⟩ k
  · change 0 ≤ f x at hx
    by_cases k : x ∈ Set.range κ
    · obtain ⟨⟨p,t⟩, rfl⟩ := k
      rw [val] at hx
      have h : 0 ≤ t := (le_min_iff.1 ((le_max_iff.1 hx).resolve_left (by norm_num))).2
      rcases h.eq_or_lt with h | h
      · exact .inr ⟨p, by rw [h]⟩
      · exact .inl (W.pos p t h)
    · rw [off k, gd] at hx
      split_ifs at hx with m
      · exact .inl m
      · norm_num at hx
omit [CompactSpace M] in
lemma reflect (o : Germ.Ori M)
    (emb : IsOpenEmbedding κ) {h : C(M, ℝ)} (hh : ∀ p t, -1 < t → t < 1 → h (κ (p, t)) = t)
    (onto : ∀ x ∈ collar h, ∃ p t, -1 < t ∧ t < 1 ∧ κ (p, t) = x) :
    Mirror h o (turnover κ) := by
  let ρ := turnover κ
  have ρk := turnover_apply emb.injective
  have two (q : P × ℝ) : flop P (flop P q) = q := Prod.ext rfl (neg_neg _)
  refine ⟨?_, ?_, ?_, ?_, fun e ↦ ?_⟩
  · intro x hx
    obtain ⟨p, t, -, -, rfl⟩ := onto x hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [← emb.continuousAt_iff]
    have : ρ ∘ κ = κ ∘ flop P := funext ρk
    rw [this]
    exact (emb.continuous.comp (flop P).continuous).continuousAt
  · intro x hx
    obtain ⟨p, t, a, b, rfl⟩ := onto x hx
    rw [ρk, hh p t a b]
    exact hh p (-t) (neg_lt_neg b) (neg_lt.1 a)
  · intro x hx
    obtain ⟨p, t, a, b, rfl⟩ := onto x hx
    rw [ρk, ρk, two]
  · intro x hx
    obtain ⟨p, t, a, b, rfl⟩ := onto x (by
      constructor
      · change -1 < h x
        rw [hx]
        norm_num
      · change h x < 1
        rw [hx]
        norm_num)
    rw [hh p t a b] at hx
    subst hx
    rw [ρk]
    exact congrArg κ (Prod.ext rfl neg_zero)
  ·
    refine Germ.Ori.pointwise fun x ↦ ?_
    let S : Opens (P × ℝ) := ⟨{q | -1 < q.2 ∧ q.2 < 1},
      (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage continuous_snd⟩
    have mem (q : S) : κ q ∈ collar h := by
      have e := hh q.1.1 q.1.2 q.2.1 q.2.2
      exact ⟨lt_of_lt_of_eq q.2.1 e.symm, lt_of_eq_of_lt e q.2.2⟩
    let j : S → collar h := fun q ↦ ⟨κ q, mem q⟩
    have hv : IsOpenEmbedding (within (collar h) ∘ j) := emb.comp S.isOpenEmbedding'
    have hj : IsOpenEmbedding j := (within_open _).isLocalHomeomorph.isOpenEmbedding_of_comp hv
      ((emb.continuous.comp continuous_subtypeVal).subtype_mk _)
    have sj : Function.Surjective j := fun ⟨x, hx⟩ ↦ by
      obtain ⟨p, t, a, b, rfl⟩ := onto x hx
      exact ⟨⟨(p, t), a, b⟩, rfl⟩
    have hf : IsOpenEmbedding (κ ∘ flop P) := emb.comp (flop P).isOpenEmbedding
    have main : (o.comap e).comap hj = ((-o).comap (within_open (collar h))).comap hj := by
      rw [o.comap_comap_of_comp_eq e hj (hf.comp S.isOpenEmbedding') (funext fun q ↦ ρk q),
        ← o.comap_comap hf S.isOpenEmbedding', ← o.comap_comap emb (flop P).isOpenEmbedding,
        Germ.flop_rev, (-o).comap_comap_of_comp_eq (within_open _) hj
          (emb.comp S.isOpenEmbedding') rfl, ← (-o).comap_comap emb S.isOpenEmbedding',
        Germ.Ori.comap_neg o emb]
    obtain ⟨q, rfl⟩ := sj x
    exact Germ.Ori.from_open hj q (by rw [main])
end Statement
end Chiral.Carrier
namespace Chiral.Carrier
open CategoryTheory Module TopologicalSpace Topology TauCeti ComplexConjugate
section Way
def way (v : ℂ) : Circle := Circle.exp (Complex.arg v)
lemma way_mul (v : ℂ) : (‖v‖ : ℂ) * way v = v := by
  rw [way, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
lemma way_coe {v : ℂ} (h : v ≠ 0) : (way v : ℂ) = v / ‖v‖ := by
  rw [eq_div_iff (by simpa using h), mul_comm, way_mul]
lemma coe_ind : IsInducing ((↑) : Circle → ℂ) := ⟨rfl⟩
lemma way_cont : ContinuousOn way {v | v ≠ 0} := by
  refine coe_ind.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun v : ℂ ↦ v / ‖v‖) ?_ fun v h ↦ way_coe h
  exact continuousOn_id.div (by fun_prop) fun v h ↦ by simpa using h
lemma way_eq {v : ℂ} {r : ℝ} {z : Circle} (hr : 0 < r) (h : v = r * z) : way v = z := by
  have hv : v ≠ 0 := by
    rw [h]
    simp [hr.ne']
  apply Circle.coe_injective
  rw [way_coe hv, h]
  have n : ‖(z : ℂ)‖ = 1 := z.norm_coe
  simp [abs_of_pos hr, hr.ne', n]
lemma way_circle (z : Circle) : way z = z := way_eq one_pos (by simp)
lemma way_mul_way {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) : way (v * w) = way v * way w := by
  refine way_eq (r := ‖v‖ * ‖w‖) (by positivity) ?_
  conv_lhs => rw [← way_mul v, ← way_mul w]
  push_cast
  ring
lemma way_real {r : ℝ} (hr : 0 < r) : way r = 1 := way_eq hr (by simp)
end Way
section Flip
variable {Y P : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace P] [T2Space P]
lemma turn_rev (e : Y ≃ₜ P × ℝ) (u : Germ.Ori Y)
    {r : Y → Y} (hr : ∀ y, e (r y) = flop P (e y)) (h : IsOpenEmbedding r) :
    u.comap h = -u := by
  let v := u.comap e.symm.isOpenEmbedding
  have back : v.comap e.isOpenEmbedding = u :=
    (u.comap_comap_of_comp_eq e.symm.isOpenEmbedding e.isOpenEmbedding IsOpenEmbedding.id
      (funext e.symm_apply_apply)).trans u.comap_id
  have key := Germ.flop_rev v
  have eq : u.comap h = (v.comap (flop P).isOpenEmbedding).comap e.isOpenEmbedding := by
    have k := (flop P).isOpenEmbedding.comp e.isOpenEmbedding
    rw [v.comap_comap_of_comp_eq _ _ k rfl]
    exact (u.comap_comap_of_comp_eq e.symm.isOpenEmbedding k h
      (funext fun y ↦ (congrArg e.symm (hr y)).symm.trans (e.symm_apply_apply _))).symm
  rw [eq, key, Germ.Ori.comap_neg, back]
end Flip
section Local
variable {X W : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace W] [T2Space W]
lemma at_piece {u v : Germ.Ori X} {e : W → X} (h : IsOpenEmbedding e)
    (k : u.comap h = v.comap h) (w : W) : u (e w) = v (e w) := by
  exact Germ.Ori.from_open h w (by rw [k])
end Local
section Plane
variable {X : Type} [TopologicalSpace X] [T2Space X]
def halves (X : Type) [TopologicalSpace X] : X × ℂ ≃ₜ (X × ℝ) × ℝ :=
  ((Homeomorph.refl X).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
    (Homeomorph.prodAssoc X ℝ ℝ).symm
def halves' (X : Type) [TopologicalSpace X] : X × ℂ ≃ₜ (X × ℝ) × ℝ :=
  (((Homeomorph.refl X).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
    ((Homeomorph.refl X).prodCongr (Homeomorph.prodComm ℝ ℝ))).trans
      (Homeomorph.prodAssoc X ℝ ℝ).symm
def bar (X : Type) [TopologicalSpace X] : X × ℂ ≃ₜ X × ℂ :=
  (Homeomorph.refl X).prodCongr Complex.conjCLE.toHomeomorph
omit [T2Space X] in
lemma bar_apply (x : X) (v : ℂ) : bar X (x, v) = (x, conj v) := rfl
lemma bar_rev
    (u : Germ.Ori (X × ℂ)) : u.comap (bar X).isOpenEmbedding = -u := by
  refine turn_rev (halves X) u (fun ⟨x, v⟩ ↦ ?_) _
  · refine Prod.ext (Prod.ext rfl ?_) ?_
    · exact Complex.conj_re v
    · exact Complex.conj_im v
def mir (X : Type) [TopologicalSpace X] (ε : ℝ) : X × ℂ ≃ₜ X × ℂ :=
  (Homeomorph.refl X).prodCongr ((Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)).trans
    (Homeomorph.addLeft (ε : ℂ)))
omit [T2Space X] in
lemma mir_apply (ε : ℝ) (x : X) (v : ℂ) : mir X ε (x, v) = (x, ε + -conj v) := rfl
lemma mir_rev (ε : ℝ)
    (u : Germ.Ori (X × ℂ)) : u.comap (mir X ε).isOpenEmbedding = -u := by
  refine turn_rev ((halves' X).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.addRight (-(ε / 2))))) u (fun ⟨x, v⟩ ↦ ?_) _
  · refine Prod.ext (Prod.ext rfl ?_) ?_
    · change ((ε : ℂ) + -conj v).im = v.im
      simp
    · change ((ε : ℂ) + -conj v).re + -(ε / 2) = -(v.re + -(ε / 2))
      simp
      ring
def slide (X : Type) [TopologicalSpace X] (ε : ℝ) : X × ℂ ≃ₜ X × ℂ :=
  (Homeomorph.refl X).prodCongr (Homeomorph.addLeft (ε : ℂ))
omit [T2Space X] in
lemma slide_apply (ε : ℝ) (x : X) (v : ℂ) : slide X ε (x, v) = (x, ε + v) := rfl
lemma slide_same (ε : ℝ)
    (u : Germ.Ori (X × ℂ)) : u.comap (slide X ε).isOpenEmbedding = u := by
  have a := mir_rev ε u
  have b := mir_rev 0 (-u)
  rw [neg_neg] at b
  rw [← a] at b
  refine Eq.trans ?_ b
  refine (u.comap_comap_of_comp_eq _ _ _ (funext fun ⟨x, v⟩ ↦ ?_)).symm
  rw [Function.comp_apply, mir_apply, mir_apply, slide_apply]
  simp
def spin (z : C(X, Circle)) : X × ℂ ≃ₜ X × ℂ where
  toFun p := (p.1, z p.1 * p.2)
  invFun p := (p.1, ((z p.1)⁻¹ : Circle) * p.2)
  left_inv p := Prod.ext rfl (by simp)
  right_inv p := Prod.ext rfl (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
omit [T2Space X] in
lemma spin_apply (z : C(X, Circle)) (x : X) (v : ℂ) : spin z (x, v) = (x, z x * v) := rfl
/-- A rotation is a product of two reflections, the first axis rotated by half the angle. -/

-- Conjugate complex conjugation by a rotation through half the angle. Composing
-- this reflection with complex conjugation gives the desired rotation.
lemma spin_exp (α : C(X, ℝ)) (u : Germ.Ori (X × ℂ)) :
    u.comap (spin (Circle.exp.comp α)).isOpenEmbedding = u := by
  let z := Circle.exp.comp (⟨fun x => α x / 2,by fun_prop⟩ : C(X,ℝ))
  let e := spin z
  let b := (bar X).isOpenEmbedding
  have k := e.symm.isOpenEmbedding.comp b
  have a : e ∘ bar X ∘ e.symm ∘ bar X = spin (Circle.exp.comp α) := by
    funext ⟨x,v⟩
    refine Prod.ext rfl ?_
    change (z x : ℂ) * conj (((z x)⁻¹ : Circle) * conj v) = (Circle.exp (α x) : ℂ) * v
    rw [Circle.coe_inv_eq_conj,map_mul,starRingEnd_self_apply,starRingEnd_self_apply,← mul_assoc,
      ← Circle.coe_mul]
    have h : z x * z x = Circle.exp (α x) := by
      change Circle.exp (α x / 2) * Circle.exp (α x / 2) = _
      rw [← Circle.exp_add,add_halves]
    rw [h]
  have q : (u.comap e.isOpenEmbedding).comap e.symm.isOpenEmbedding = u :=
    (u.comap_comap_of_comp_eq _ _ IsOpenEmbedding.id (funext e.apply_symm_apply)).trans u.comap_id
  rw [← u.comap_comap_of_comp_eq e.isOpenEmbedding (b.comp k) _ a,
    ← (u.comap e.isOpenEmbedding).comap_comap b k,bar_rev,Germ.Ori.comap_neg]
  rw [← (u.comap e.isOpenEmbedding).comap_comap e.symm.isOpenEmbedding b,q,bar_rev,neg_neg]
omit [T2Space X] in
lemma local_log (z : C(X, Circle)) (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (α : C(U, ℝ)), ∀ y : U, Circle.exp (α y) = z y := by
  let f (y : X) : ℂ := ((z y / z x : Circle) : ℂ)
  have hf : Continuous f := coe_ind.continuous.comp (z.continuous.div_const _)
  refine ⟨⟨f ⁻¹' Complex.slitPlane, Complex.isOpen_slitPlane.preimage hf⟩, ?_,
    ⟨fun y ↦ Complex.arg (f y) + Complex.arg (z x : ℂ), ?_⟩, fun y ↦ ?_⟩
  · change f x ∈ Complex.slitPlane
    simp [f]
  · refine Continuous.add ?_ continuous_const
    exact continuous_iff_continuousAt.2 fun y ↦ ContinuousAt.comp (f := fun y ↦ f (Subtype.val y))
      (Complex.continuousAt_arg y.2) (hf.comp continuous_subtypeVal).continuousAt
  · change Circle.exp (Complex.arg (f y) + Complex.arg (z x : ℂ)) = z y
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, div_mul_cancel]
lemma spin_same (z : C(X, Circle)) (u : Germ.Ori (X × ℂ)) :
    u.comap (spin z).isOpenEmbedding = u := by
  refine Germ.Ori.pointwise fun ⟨x, v⟩ ↦ ?_
  obtain ⟨U, hx, α, hα⟩ := local_log z x
  let j : U × ℂ → X × ℂ := Prod.map Subtype.val id
  have hj : IsOpenEmbedding j := U.isOpenEmbedding'.prodMap IsOpenEmbedding.id
  refine at_piece hj ?_ (⟨x, hx⟩, v)
  have hc := hj.comp (spin (Circle.exp.comp α)).isOpenEmbedding
  rw [u.comap_comap_of_comp_eq (spin z).isOpenEmbedding hj hc (funext fun ⟨y, w⟩ ↦ ?_),
    ← u.comap_comap hj (spin (Circle.exp.comp α)).isOpenEmbedding, spin_exp]
  change (((y : X), (z y : ℂ) * w) : X × ℂ) = (↑y, Circle.exp (α y) * w)
  rw [hα]
def off (X : Type) [TopologicalSpace X] : Opens (X × ℂ) :=
  ⟨{p | p.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩
def polar (X : Type) [TopologicalSpace X] (s : ℝ) : off X ≃ₜ (X × Circle) × ℝ where
  toFun p := ((p.1.1, way p.1.2), Real.log ‖p.1.2‖ - s)
  invFun q := ⟨(q.1.1, (Real.exp (q.2 + s) : ℂ) * q.1.2), by
    change _ ≠ (0 : ℂ)
    simp⟩
  left_inv p := by
    have hp : p.1.2 ≠ 0 := p.2
    refine Subtype.ext (Prod.ext rfl ?_)
    change ((Real.exp (Real.log ‖p.1.2‖ - s + s) : ℝ) : ℂ) * way p.1.2 = p.1.2
    rw [sub_add_cancel, Real.exp_log (norm_pos_iff.2 hp), way_mul]
  right_inv q := by
    refine Prod.ext (Prod.ext rfl (way_eq (Real.exp_pos _) rfl)) ?_
    change Real.log ‖(Real.exp (q.2 + s) : ℂ) * q.1.2‖ - s = q.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le, Real.log_exp, add_sub_cancel_right]
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk (by fun_prop) ?_) ?_
    · exact way_cont.comp_continuous (by fun_prop) fun p ↦ p.2
    · exact (Continuous.log (by fun_prop) fun p ↦ norm_ne_zero_iff.2 p.2).sub continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
def inv (X : Type) [TopologicalSpace X] (s : ℝ) : off X ≃ₜ off X :=
  ((polar X s).trans (flop _)).trans (polar X s).symm
omit [T2Space X] in
lemma inv_apply (s : ℝ) (p : off X) :
    (inv X s p : X × ℂ) = (p.1.1, (Real.exp (2 * s) : ℂ) * (conj p.1.2)⁻¹) := by
  have hp : p.1.2 ≠ 0 := p.2
  refine Prod.ext rfl ?_
  change ((Real.exp (-(Real.log ‖p.1.2‖ - s) + s) : ℝ) : ℂ) * way p.1.2 = _
  have e : Real.exp (-(Real.log ‖p.1.2‖ - s) + s) = Real.exp (2 * s) * ‖p.1.2‖⁻¹ := by
    rw [show -(Real.log ‖p.1.2‖ - s) + s = 2 * s - Real.log ‖p.1.2‖ by ring, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 hp), div_eq_mul_inv]
  rw [e, way_coe hp]
  push_cast
  rw [mul_assoc]
  congr 1
  have k : (‖p.1.2‖ : ℂ) ≠ 0 := by simpa using hp
  have l : conj p.1.2 ≠ 0 := by simpa using hp
  field_simp
  rw [Complex.mul_conj']
lemma inv_rev (s : ℝ)
    (u : Germ.Ori (off X)) : u.comap (inv X s).isOpenEmbedding = -u := by
  refine turn_rev (polar X s) u (fun p ↦ ?_) _
  · exact (polar X s).apply_symm_apply _
def hop (X : Type) [TopologicalSpace X] (c : ℝ) (u : X → Circle) (ε : ℝ) (p : off X) : X × ℂ :=
  (p.1.1, ε + c * u p.1.1 * (p.1.2)⁻¹)
omit [T2Space X] in
lemma hop_eq {c : ℝ} (hc : 0 < c) (z : C(X, Circle)) (ε : ℝ) :
    hop X c z ε = slide X ε ∘ spin z ∘ bar X ∘ Subtype.val ∘ inv X (Real.log c / 2) := by
  funext p
  have e := inv_apply (Real.log c / 2) p
  simp only [Function.comp_apply]
  rw [e, bar_apply, spin_apply, slide_apply, hop]
  refine Prod.ext rfl ?_
  rw [show 2 * (Real.log c / 2) = Real.log c by ring, Real.exp_log hc]
  simp only [map_mul, map_inv₀, Complex.conj_conj, Complex.conj_ofReal]
  ring
omit [T2Space X] in
lemma hop_open {c : ℝ} (hc : 0 < c) (z : C(X, Circle)) (ε : ℝ) :
    IsOpenEmbedding (hop X c z ε) := by
  rw [hop_eq hc]
  exact (slide X ε).isOpenEmbedding.comp ((spin z).isOpenEmbedding.comp
    ((bar X).isOpenEmbedding.comp ((off X).isOpenEmbedding'.comp (inv X _).isOpenEmbedding)))
lemma hop_same {c : ℝ} (hc : 0 < c)
    (z : C(X, Circle)) (ε : ℝ) (u : Germ.Ori (X × ℂ)) :
    u.comap (hop_open hc z ε) = u.comap (off X).isOpenEmbedding' := by
  have h₁ := (inv X (Real.log c / 2)).isOpenEmbedding
  have h₂ := (off X).isOpenEmbedding'.comp h₁
  have h₃ := (bar X).isOpenEmbedding.comp h₂
  have h₄ := (spin z).isOpenEmbedding.comp h₃
  have h₅ := (slide X ε).isOpenEmbedding.comp h₄
  calc u.comap (hop_open hc z ε)
      = u.comap h₅ := u.comap_congr _ _ (hop_eq hc z ε)
    _ = (u.comap (slide X ε).isOpenEmbedding).comap h₄ := (u.comap_comap _ h₄).symm
    _ = u.comap h₄ := by rw [slide_same]
    _ = (u.comap (spin z).isOpenEmbedding).comap h₃ := (u.comap_comap _ h₃).symm
    _ = u.comap h₃ := by rw [spin_same]
    _ = (u.comap (bar X).isOpenEmbedding).comap h₂ := (u.comap_comap _ h₂).symm
    _ = (-u).comap h₂ := by rw [bar_rev]
    _ = ((-u).comap (off X).isOpenEmbedding').comap h₁ := ((-u).comap_comap _ h₁).symm
    _ = u.comap (off X).isOpenEmbedding' := by
      rw [inv_rev, Germ.Ori.comap_neg, neg_neg]
end Plane
end Chiral.Carrier
namespace Chiral.Carrier
open TopologicalSpace Topology ComplexConjugate
def trunc (r : ℝ) : ℝ := max 0 (min 1 r)
lemma trunc_cont : Continuous trunc := by
  unfold trunc
  fun_prop
lemma trunc_zero {r : ℝ} (h : r ≤ 0) : trunc r = 0 := by
  rw [trunc, min_eq_right (h.trans zero_le_one), max_eq_left h]
lemma trunc_one {r : ℝ} (h : 1 ≤ r) : trunc r = 1 := by
  rw [trunc, min_eq_left h, max_eq_right zero_le_one]
lemma trunc_nonneg (r : ℝ) : 0 ≤ trunc r := le_max_left _ _
lemma trunc_le (r : ℝ) : trunc r ≤ 1 := max_le zero_le_one (min_le_left _ _)
def bud (w : ℂ) : ℂ := (trunc (2 - 4 * ‖w‖) : ℂ) * w⁻¹
def far (q : ℂ) : ℂ := (trunc (‖q‖ - 2) : ℂ) * q
def pant (a : Circle) (q : ℂ) : ℂ := far q + (3 / 4 : ℝ) * a * (bud (q - 1) + bud (q + 1))
def size (q : ℂ) : ℝ := ‖far q‖ + 3 / 4 * (‖bud (q - 1)‖ + ‖bud (q + 1)‖)
lemma bud_zero {w : ℂ} (h : 1 / 2 ≤ ‖w‖) : bud w = 0 := by
  rw [bud, trunc_zero (by linarith), Complex.ofReal_zero, zero_mul]
lemma bud_one {w : ℂ} (h : ‖w‖ ≤ 1 / 4) : bud w = w⁻¹ := by
  rw [bud, trunc_one (by linarith), Complex.ofReal_one, one_mul]
lemma bud_le (w : ℂ) : ‖bud w‖ ≤ ‖w‖⁻¹ := by
  rw [bud, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (trunc_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) (trunc_le _)
lemma far_zero {q : ℂ} (h : ‖q‖ ≤ 2) : far q = 0 := by
  rw [far, trunc_zero (by linarith), Complex.ofReal_zero, zero_mul]
lemma far_one {q : ℂ} (h : 3 ≤ ‖q‖) : far q = q := by
  rw [far, trunc_one (by linarith), Complex.ofReal_one, one_mul]
lemma far_le (q : ℂ) : ‖far q‖ ≤ ‖q‖ := by
  rw [far, norm_mul, Complex.norm_real, Real.norm_of_nonneg (trunc_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) (trunc_le _)
lemma gap (q : ℂ) : 2 ≤ ‖q - 1‖ + ‖q + 1‖ := by
  have := norm_sub_le (q + 1) (q - 1)
  rw [show q + 1 - (q - 1) = 2 by ring] at this
  simp at this
  linarith
lemma near_one (q : ℂ) : ‖q‖ ≤ ‖q - 1‖ + 1 := by
  have := norm_add_le (q - 1) 1
  simpa using this
lemma near_neg (q : ℂ) : ‖q‖ ≤ ‖q + 1‖ + 1 := by
  have := norm_sub_le (q + 1) 1
  simpa using this
lemma parts (q : ℂ) :
    (bud (q - 1) = 0 ∧ bud (q + 1) = 0) ∨ (far q = 0 ∧ bud (q + 1) = 0) ∨
      (far q = 0 ∧ bud (q - 1) = 0) := by
  by_cases h : 1 / 2 ≤ ‖q - 1‖
  · by_cases k : 1 / 2 ≤ ‖q + 1‖
    · exact Or.inl ⟨bud_zero h, bud_zero k⟩
    · exact Or.inr (Or.inr ⟨far_zero (by linarith [near_neg q]), bud_zero h⟩)
  · exact Or.inr (Or.inl ⟨far_zero (by linarith [near_one q]), bud_zero (by linarith [gap q])⟩)
lemma pant_norm (a : Circle) (q : ℂ) : ‖pant a q‖ = size q := by
  have e (w : ℂ) : ‖(3 / 4 : ℝ) * (a : ℂ) * w‖ = 3 / 4 * ‖w‖ := by
    rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  rw [pant, size]
  rcases parts q with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h, k] <;> simp only [zero_add, add_zero, norm_zero, mul_zero, e]
lemma size_conj (q : ℂ) : size (conj q) = size q := by
  have a (w : ℂ) : ‖bud (conj w)‖ = ‖bud w‖ := by
    rw [bud, bud, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_conj]
  have b : ‖far (conj q)‖ = ‖far q‖ := by
    rw [far, far, norm_mul, norm_mul, Complex.norm_conj]
  rw [size, size, b, show conj q - 1 = conj (q - 1) by simp, show conj q + 1 = conj (q + 1) by simp,
    a, a]
def leaf (a : Circle) (r : Fin 3) (v : ℂ) : ℂ :=
  match r with
  | 0 => v
  | 1 => 1 + (3 / 4 : ℝ) * a * v⁻¹
  | 2 => -1 + (3 / 4 : ℝ) * a * v⁻¹
lemma small_inv (a : Circle) {v : ℂ} (h : 3 ≤ ‖v‖) : ‖((3 / 4 : ℝ) * a * v⁻¹ : ℂ)‖ ≤ 1 / 4 := by
  rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg (by norm_num)]
  have : ‖v‖⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h
  linarith
lemma pant_one (a : Circle) {q : ℂ} (h : ‖q - 1‖ ≤ 1 / 4) :
    pant a q = (3 / 4 : ℝ) * a * (q - 1)⁻¹ := by
  rw [pant, far_zero (by linarith [near_one q]), bud_one h, bud_zero (by linarith [gap q]),
    zero_add, add_zero]
lemma pant_neg (a : Circle) {q : ℂ} (h : ‖q + 1‖ ≤ 1 / 4) :
    pant a q = (3 / 4 : ℝ) * a * (q + 1)⁻¹ := by
  rw [pant, far_zero (by linarith [near_neg q]), bud_one h, bud_zero (by linarith [gap q]),
    zero_add, zero_add]
lemma pant_far (a : Circle) {q : ℂ} (h : 3 ≤ ‖q‖) : pant a q = q := by
  rw [pant, far_one h, bud_zero (by linarith [near_one q]), bud_zero (by linarith [near_neg q])]
  simp
lemma twice (a : Circle) (v : ℂ) :
    ((3 / 4 : ℝ) : ℂ) * (a : ℂ) * (((3 / 4 : ℝ) : ℂ) * (a : ℂ) * v⁻¹)⁻¹ = v := by
  have ha : (a : ℂ) ≠ 0 := a.coe_ne_zero
  by_cases hv : v = 0
  · simp [hv]
  · push_cast
    field_simp
lemma pant_leaf (a : Circle) (r : Fin 3) {v : ℂ} (h : 3 ≤ ‖v‖) : pant a (leaf a r v) = v := by
  have k := small_inv a h
  match r with
  | 0 => exact pant_far a h
  | 1 =>
    have e : leaf a 1 v - 1 = (3 / 4 : ℝ) * a * v⁻¹ := add_sub_cancel_left _ _
    rw [pant_one a (e ▸ k), e, twice]
  | 2 =>
    have e : leaf a 2 v + 1 = (3 / 4 : ℝ) * a * v⁻¹ := by
      rw [leaf]
      ring
    rw [pant_neg a (e ▸ k), e, twice]
lemma sheet (a : Circle) {q : ℂ} (h : 3 < ‖pant a q‖) : ∃ r, leaf a r (pant a q) = q := by
  rw [pant_norm, size] at h
  have half {w : ℂ} (h : 3 < 3 / 4 * ‖bud w‖) : ‖w‖ ≤ 1 / 4 := by
    by_contra c
    have c := not_le.1 c
    have := (bud_le w).trans (inv_anti₀ (by norm_num) c.le)
    norm_num at this
    linarith
  rcases parts q with ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ <;> rw [k, l] at h <;> simp only [zero_add, add_zero, norm_zero, mul_zero] at h
  · have : 3 ≤ ‖q‖ := (h.trans_le (far_le q)).le
    exact ⟨0, pant_far a this⟩
  · refine ⟨1, ?_⟩
    rw [leaf, pant_one a (half h), twice]
    ring
  · refine ⟨2, ?_⟩
    rw [leaf, pant_neg a (half h), twice]
    ring
def Holes : Set ℂ := {q | q ≠ 1 ∧ q ≠ -1}
lemma holes_open : IsOpen Holes := isOpen_ne.inter isOpen_ne
lemma leaf_holes (a : Circle) (r : Fin 3) {v : ℂ} (h : 3 ≤ ‖v‖) : leaf a r v ∈ Holes := by
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num at h
  have k := small_inv a h
  have nz : ((3 / 4 : ℝ) * a * v⁻¹ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) a.coe_ne_zero) (inv_ne_zero hv)
  match r with
  | 0 =>
    constructor <;> rintro rfl <;> norm_num [leaf] at h
  | 1 =>
    refine ⟨fun e ↦ nz ?_, fun e ↦ ?_⟩
    · rw [leaf] at e
      exact add_eq_left.1 e
    · rw [leaf] at e
      rw [show ((3 / 4 : ℝ) * a * v⁻¹ : ℂ) = -2 by linear_combination e] at k
      norm_num at k
  | 2 =>
    refine ⟨fun e ↦ ?_, fun e ↦ nz ?_⟩
    · rw [leaf] at e
      rw [show ((3 / 4 : ℝ) * a * v⁻¹ : ℂ) = 2 by linear_combination e] at k
      norm_num at k
    · rw [leaf] at e
      exact add_eq_left.1 e
lemma far_cont : Continuous far :=
  (Complex.continuous_ofReal.comp (trunc_cont.comp (continuous_norm.sub continuous_const))).mul
    continuous_id
lemma bud_cont : ContinuousOn bud {w | w ≠ 0} :=
  (Complex.continuous_ofReal.comp (trunc_cont.comp (continuous_const.sub
    (continuous_const.mul continuous_norm)))).continuousOn.mul (continuousOn_id.inv₀ fun _ h ↦ h)
lemma pant_cont : ContinuousOn (fun p : Circle × ℂ ↦ pant p.1 p.2) {p | p.2 ∈ Holes} := by
  have a : ContinuousOn (fun p : Circle × ℂ ↦ bud (p.2 - 1)) {p | p.2 ∈ Holes} :=
    bud_cont.comp (by fun_prop) fun p hp ↦ sub_ne_zero.2 hp.1
  have b : ContinuousOn (fun p : Circle × ℂ ↦ bud (p.2 + 1)) {p | p.2 ∈ Holes} :=
    bud_cont.comp (by fun_prop) fun p hp e ↦ hp.2 (eq_neg_of_add_eq_zero_left e)
  have c : Continuous fun p : Circle × ℂ ↦ ((3 / 4 : ℝ) : ℂ) * (p.1 : ℂ) := by fun_prop
  exact (far_cont.comp continuous_snd).continuousOn.add (c.continuousOn.mul (a.add b))
lemma core {q : ℂ} (h : size q ≤ 4) (hq : q ∈ Holes) :
    ‖q‖ ≤ 4 ∧ 1 / 8 ≤ ‖q - 1‖ ∧ 1 / 8 ≤ ‖q + 1‖ := by
  have f := norm_nonneg (far q)
  have g := norm_nonneg (bud (q - 1))
  have k := norm_nonneg (bud (q + 1))
  rw [size] at h
  have half {w : ℂ} (nz : w ≠ 0) (h : 3 / 4 * ‖bud w‖ ≤ 4) : 1 / 8 ≤ ‖w‖ := by
    by_contra c
    have c := not_le.1 c
    rw [bud_one (by linarith), norm_inv] at h
    have := inv_anti₀ (norm_pos_iff.2 nz) c.le
    norm_num at this
    linarith
  refine ⟨?_, half (sub_ne_zero.2 hq.1) (by linarith),
    half (fun e ↦ hq.2 (eq_neg_of_add_eq_zero_left e)) (by linarith)⟩
  by_contra c
  rw [far_one (by linarith)] at h
  linarith
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti ComplexConjugate
variable {Y S : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
section Extend
variable {Z : Type} [TopologicalSpace Z] {τ : S × ℂ → Y} (hτ : IsOpenEmbedding τ)
include hτ
omit [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
lemma extend_on {g : S × ℂ → Z} (e : Z) {p : S × ℂ} (hg : ContinuousAt g p) :
    ContinuousAt (Function.extend τ g fun _ ↦ e) (τ p) := by
  rw [← hτ.continuousAt_iff]
  have : (Function.extend τ g fun _ ↦ e) ∘ τ = g := funext fun q ↦ hτ.injective.extend_apply _ _ _
  rwa [this]
omit [CompactSpace Y] [T2Space S] in
lemma extend_off {g : S × ℂ → Z} {e : Z} {k : Y} (hk : k ∉ Set.range τ)
    (hg : ∀ O ∈ 𝓝 e, ∃ R : ℝ, ∀ p : S × ℂ, R < ‖p.2‖ → g p ∈ O) :
    ContinuousAt (Function.extend τ g fun _ ↦ e) k := by
  intro O hO
  rw [Function.extend_apply' _ _ _ hk] at hO
  obtain ⟨R, hR⟩ := hg O hO
  have hC : IsClosed (τ '' (Set.univ ×ˢ Metric.closedBall 0 R)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
  refine Filter.mem_map.2 (Filter.mem_of_superset (hC.isOpen_compl.mem_nhds
    fun ⟨p, _, h⟩ ↦ hk ⟨p, h⟩) fun l hl ↦ ?_)
  change Function.extend τ g (fun _ ↦ e) l ∈ O
  by_cases h : l ∈ Set.range τ
  · obtain ⟨p, rfl⟩ := h
    rw [hτ.injective.extend_apply]
    refine hR p (not_le.1 fun c ↦ hl ⟨p, ⟨trivial, ?_⟩, rfl⟩)
    simpa using c
  · rw [Function.extend_apply' _ _ _ h]
    exact mem_of_mem_nhds hO
end Extend
section Space
variable (τ : S × ℂ → Y) (U : C(S, Circle))
def outer (τ : S × ℂ → Y) : Set Y := (τ '' (Set.univ ×ˢ Metric.closedBall 0 3))ᶜ
variable {τ U}
omit [CompactSpace Y] [T2Space S] in
lemma outer_open (hτ : IsOpenEmbedding τ) : IsOpen (outer τ) :=
  ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed.isOpen_compl
omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] in
lemma mem_outer {τ : S × ℂ → Y} (hτ : Function.Injective τ) {p : S × ℂ} :
    τ p ∈ outer τ ↔ 3 < ‖p.2‖ := by
  constructor
  · intro h
    refine not_le.1 fun c ↦ h ⟨p, ⟨trivial, ?_⟩, rfl⟩
    simpa using c
  · rintro h ⟨q, ⟨-, hq⟩, e⟩
    rw [hτ e] at hq
    simp only [Metric.mem_closedBall, dist_zero_right] at hq
    exact not_lt.2 hq h
omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] in
lemma outer_off {τ : S × ℂ → Y} {k : Y} (h : k ∉ Set.range τ) : k ∈ outer τ :=
  fun ⟨p, _, e⟩ ↦ h ⟨p, e⟩
end Space
def hole (S : Type) [TopologicalSpace S] : Opens (S × ℂ) :=
  ⟨{p | p.2 ∈ Holes}, holes_open.preimage continuous_snd⟩
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti ComplexConjugate
section Null
variable {M X : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace X]
  [T2Space X]
  (o : Germ.Ori M)
lemma null {i : C(X, M)} (hi : IsOpenEmbedding i) (r : X ≃ₜ X)
    (rev : (o.comap hi).comap r.isOpenEmbedding = -o.comap hi) :
    Chiral.Level.sig (Germ.B o) (Germ.carried (Set.range i)) = 0 := by
  let j : C(X, M) := ⟨i ∘ r, hi.continuous.comp r.continuous⟩
  have hj : IsOpenEmbedding j := hi.comp r.isOpenEmbedding
  have or : (-o).comap hj = o.comap hi := by
    rw [Germ.Ori.comap_neg, ← o.comap_comap hi r.isOpenEmbedding, rev, neg_neg]
  have := hi.locallyCompactSpace
  have key := single o (-o) hi hj or
  have eq : Set.range j = Set.range i := r.surjective.range_comp i
  rw [flip, eq] at key
  linarith
def keep (r : X ≃ₜ X) (U : Opens X) (h : ∀ x, x ∈ U ↔ r x ∈ U) : U ≃ₜ U :=
  r.subtype h
lemma keep_rev (u : Germ.Ori X) (r : X ≃ₜ X)
    (rev : u.comap r.isOpenEmbedding = -u) (U : Opens X) (h : ∀ x, x ∈ U ↔ r x ∈ U) :
    (u.comap (within_open U)).comap (keep r U h).isOpenEmbedding = -u.comap (within_open U) := by
  have k : IsOpenEmbedding (r ∘ within U) := r.isOpenEmbedding.comp (within_open U)
  rw [u.comap_comap_of_comp_eq (within_open U) (keep r U h).isOpenEmbedding k rfl,
    ← u.comap_comap r.isOpenEmbedding (within_open U), rev, Germ.Ori.comap_neg]
end Null
variable {Y S : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {τ : S × ℂ → Y} {U : C(S, Circle)}
abbrev Outer (hτ : IsOpenEmbedding τ) : Opens Y := ⟨outer τ, outer_open hτ⟩
def ratio (r : ℝ) : ℝ := r / (1 + r)
lemma ratio_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : ratio r ≤ ratio s := by
  rw [ratio, ratio, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith
def rad (τ : S × ℂ → Y) : Y → ℝ := Function.extend τ (fun p ↦ ratio ‖p.2‖) fun _ ↦ 1
omit [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
lemma rad_on (hτ : IsOpenEmbedding τ) (p : S × ℂ) : rad τ (τ p) = ratio ‖p.2‖ :=
  hτ.injective.extend_apply _ _ _
omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace S] [T2Space S] [CompactSpace S] in
lemma rad_off {k : Y} (h : k ∉ Set.range τ) : rad τ k = 1 := Function.extend_apply' _ _ _ h
omit [CompactSpace Y] [T2Space S] in
lemma rad_cont (hτ : IsOpenEmbedding τ) : Continuous (rad τ) := by
  refine continuous_iff_continuousAt.2 fun k ↦ ?_
  by_cases h : k ∈ Set.range τ
  · obtain ⟨p, rfl⟩ := h
    have : Continuous fun p : S × ℂ ↦ ‖p.2‖ := by fun_prop
    exact extend_on hτ _ (this.div (continuous_const.add this)
      fun p ↦ (by positivity : 1 + ‖p.2‖ ≠ 0)).continuousAt
  · refine extend_off hτ h fun O hO ↦ ?_
    obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨ε⁻¹, fun p hp ↦ sub ?_⟩
    have pos : 0 < ‖p.2‖ := (inv_pos.2 hε).trans hp
    rw [Metric.mem_ball, dist_eq_norm, ratio, div_sub_one (by linarith), Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < 1 + ‖p.2‖ by linarith), div_lt_iff₀ (by linarith),
      show ‖p.2‖ - (1 + ‖p.2‖) = -1 by ring, abs_neg, abs_one]
    have := (inv_lt_iff_one_lt_mul₀ hε).1 hp
    linarith
variable (hτ : IsOpenEmbedding τ) (o : Germ.Ori Y)
include hτ in
omit [CompactSpace S] in
lemma tube_null {t : ℝ} (ht : t ≤ 1) :
    Chiral.Level.sig (Germ.B o) (Germ.carried {k | rad τ k < t}) = 0 := by
  let W : Opens (S × ℂ) := ⟨{p | ratio ‖p.2‖ < t}, by
    have : Continuous fun p : S × ℂ ↦ ‖p.2‖ := by fun_prop
    exact isOpen_lt (this.div (continuous_const.add this)
      fun p ↦ (by positivity : 1 + ‖p.2‖ ≠ 0)) continuous_const⟩
  let i : C(W, Y) := ⟨fun p ↦ τ p, hτ.continuous.comp continuous_subtypeVal⟩
  have hi : IsOpenEmbedding i := hτ.comp (within_open W)
  have hW (p : S × ℂ) : p ∈ W ↔ bar S p ∈ W := by
    change ratio ‖p.2‖ < t ↔ ratio ‖conj p.2‖ < t
    rw [Complex.norm_conj]
  have e : o.comap hi = (o.comap hτ).comap (within_open W) :=
    (o.comap_comap_of_comp_eq hτ (within_open W) hi rfl).symm
  have key := null o hi (keep (bar S) W hW)
    (e ▸ keep_rev (o.comap hτ) (bar S) (bar_rev _) W hW)
  have all : Set.range i = {k | rad τ k < t} := by
    ext k
    constructor
    · rintro ⟨p, rfl⟩
      change rad τ (τ p) < t
      rw [rad_on hτ]
      exact p.2
    · intro hk
      by_cases h : k ∈ Set.range τ
      · obtain ⟨p, rfl⟩ := h
        have hk : rad τ (τ p) < t := hk
        rw [rad_on hτ] at hk
        exact ⟨⟨p, hk⟩, rfl⟩
      · have hk : rad τ k < t := hk
        rw [rad_off h] at hk
        exact absurd hk (not_lt.2 ht)
  rwa [all] at key
structure Trio (hτ : IsOpenEmbedding τ) (o : Germ.Ori Y) (U : C(S, Circle))
    (K : Type) [TopologicalSpace K] [T2Space K] extends
    Assembly (fun p : hole S ↦ -ratio (size p.1.2)) (fun k : Outer hτ ↦ -rad τ k) (-1) (-(3/4))
      ((o.comap hτ).comap (within_open (hole S))) (o.comap (within_open (Outer hτ))) K where
  base : C(K,Y)
  core : ∀ p, base (a p) = τ (p.1.1, pant (U p.1.1) p.1.2)
  sheet : ∀ r x, base (b r x) = x
  edge : ∀ p r x, a p = b r x → p.1.2 = leaf (U p.1.1) r (pant (U p.1.1) p.1.2)
lemma height_cont (S : Type) [TopologicalSpace S] :
    Continuous fun p : hole S ↦ -ratio (size p.1.2) := by
  have c : Continuous fun p : hole S ↦ size p.1.2 := by
    simp_rw [← pant_norm 1]
    exact (pant_cont.comp_continuous (f := fun p : hole S ↦ (1,p.1.2)) (by fun_prop) fun p ↦ p.2).norm
  exact (c.div (continuous_const.add c) fun p ↦ by
    change 1 + size p.1.2 ≠ (0:ℝ)
    rw [← pant_norm 1]
    positivity).neg
lemma height_compact (S : Type) [TopologicalSpace S] [CompactSpace S] :
    IsCompact {p : hole S | -(4/5) ≤ -ratio (size p.1.2)} := by
  let C : Set (S × ℂ) := {p | ‖p.2‖ ≤ 4 ∧ 1 / 8 ≤ ‖p.2 - 1‖ ∧ 1 / 8 ≤ ‖p.2 + 1‖}
  have hC : IsCompact C := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 4)).of_isClosed_subset ?_ ?_
    · have a : Continuous fun p : S × ℂ ↦ ‖p.2‖ := by fun_prop
      have b : Continuous fun p : S × ℂ ↦ ‖p.2 - 1‖ := by fun_prop
      have c : Continuous fun p : S × ℂ ↦ ‖p.2 + 1‖ := by fun_prop
      exact (isClosed_le a continuous_const).inter ((isClosed_le continuous_const b).inter
        (isClosed_le continuous_const c))
    · exact fun p hp ↦ ⟨trivial, by simpa using hp.1⟩
  have CH : C ⊆ {p | p.2 ∈ Holes} := by
    rintro ⟨x, q⟩ ⟨-, h, k⟩
    constructor
    · rintro rfl
      norm_num at h
    · rintro rfl
      norm_num at k
  have hC' : IsCompact {p : hole S | p.1 ∈ C} := by
    rw [Subtype.isCompact_iff]
    convert hC using 1
    ext p
    exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ h, fun h ↦ ⟨⟨p, CH h⟩, h, rfl⟩⟩
  refine hC'.of_isClosed_subset (isClosed_le continuous_const (height_cont S)) fun p h ↦ core ?_ p.2
  have k : ratio (size p.1.2) ≤ 4/5 := neg_le_neg_iff.1 h
  have l : 0 ≤ size p.1.2 := by rw [← pant_norm 1]; positivity
  rw [ratio, div_le_iff₀ (by linarith)] at k
  linarith
omit [T2Space Y] [CompactSpace S] [CompactSpace Y] [T2Space S] in
lemma over_outer (hτ : IsOpenEmbedding τ) {x} (h : 3/4 < rad τ x) : x ∈ outer τ := by
  by_cases m : x ∈ Set.range τ
  · obtain ⟨p, rfl⟩ := m
    rw [rad_on hτ] at h
    exact (mem_outer hτ.injective).2 (not_le.1 fun c ↦
      not_le.2 h ((ratio_mono (norm_nonneg _) c).trans (by norm_num [ratio])))
  · exact outer_off m
def arm (q : ℂ) : Fin 3 := if 2 < ‖q‖ then 0 else if ‖q - 1‖ ≤ 1/4 then 1 else 2
lemma arm_leaf (u : Circle) (r : Fin 3) {v : ℂ} (h : 3 < ‖v‖) : arm (leaf u r v) = r := by
  have k := small_inv u h.le
  match r with
  | 0 => rw [leaf, arm, ite_eq_left (by linarith)]
  | 1 =>
    have m : ‖leaf u 1 v - 1‖ ≤ 1/4 := by simpa [leaf] using k
    rw [arm, ite_eq_right (by linarith [near_one (leaf u 1 v)]), ite_eq_left m]
  | 2 =>
    have m : ‖leaf u 2 v + 1‖ ≤ 1/4 := by simpa [leaf] using k
    rw [arm, ite_eq_right (by linarith [near_neg (leaf u 2 v)]), ite_eq_right (by linarith [gap (leaf u 2 v)])]
lemma join (hτ : IsOpenEmbedding τ) (o : Germ.Ori Y)
    (U : C(S,Circle)) : ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K),
      Nonempty (Trio hτ o U K) := by
  let A := hole S
  let W : Opens (S × ℂ) := ⟨{p | 3 < ‖p.2‖}, isOpen_lt continuous_const (by fun_prop)⟩
  let f' (s : Fin 3) : W → A := fun p ↦ ⟨(p.1.1, leaf (U p.1.1) s p.1.2), leaf_holes _ _ p.2.le⟩
  have nz (p : W) : p.1.2 ≠ 0 := fun h ↦ by
    have := p.2
    change 3 < ‖p.1.2‖ at this
    rw [h] at this
    norm_num at this
  have hf (s : Fin 3) : IsOpenEmbedding (within A ∘ f' s) ∧
      ∀ h : IsOpenEmbedding (within A ∘ f' s), (o.comap hτ).comap h =
        (o.comap hτ).comap (within_open W) := by
    have sub : W ≤ off S := fun p hp ↦ nz ⟨p, hp⟩
    have two (ε : ℝ) (h : within A ∘ f' s = hop S (3 / 4) U ε ∘ nest sub) :
        IsOpenEmbedding (within A ∘ f' s) ∧ ∀ h : IsOpenEmbedding (within A ∘ f' s),
          (o.comap hτ).comap h = (o.comap hτ).comap (within_open W) := by
      have ho := hop_open (X := S) (c := 3 / 4) (by norm_num) U ε
      refine ⟨h ▸ ho.comp (nest_open sub), fun k ↦ ?_⟩
      rw [(o.comap hτ).comap_congr k (ho.comp (nest_open sub)) h,
        ← (o.comap hτ).comap_comap ho (nest_open sub), hop_same (by norm_num) U ε]
      exact (o.comap hτ).comap_comap_of_comp_eq _ _ _ rfl
    match s with
    | 0 =>
      have : within A ∘ f' 0 = within W := rfl
      exact ⟨this ▸ within_open W, fun h ↦ (o.comap hτ).comap_congr _ _ this⟩
    | 1 =>
      refine two 1 (funext fun p ↦ Prod.ext rfl ?_)
      change (1 + (3 / 4 : ℝ) * (U p.1.1 : ℂ) * (p.1.2)⁻¹ : ℂ) = ((1 : ℝ) : ℂ) + _
      rw [Complex.ofReal_one]
      rfl
    | 2 =>
      refine two (-1) (funext fun p ↦ Prod.ext rfl ?_)
      change (-1 + (3 / 4 : ℝ) * (U p.1.1 : ℂ) * (p.1.2)⁻¹ : ℂ) = ((-1 : ℝ) : ℂ) + _
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      rfl
  have hi (r) : IsOpenEmbedding (f' r) :=
    (within_open A).isLocalHomeomorph.isOpenEmbedding_of_comp (hf r).1
      (continuous_induced_rng.2 (hf r).1.continuous)
  let g : W → Outer hτ := fun p ↦ ⟨τ p.1, (mem_outer hτ.injective).2 p.2⟩
  have hw : IsOpenEmbedding (within (Outer hτ) ∘ g) := hτ.comp (within_open W)
  have hg : IsOpenEmbedding g := (within_open _).isLocalHomeomorph.isOpenEmbedding_of_comp hw
    (continuous_induced_rng.2 hw.continuous)
  have one (r s x y) (e : f' r x = f' s y) : r = s :=
    (arm_leaf _ _ x.2).symm.trans ((congrArg (fun p : A ↦ arm p.1.2) e).trans (arm_leaf _ _ y.2))
  let a := (o.comap hτ).comap (within_open A)
  let b := o.comap (within_open (Outer hτ))
  have agree (r) : a.comap (hi r) = b.comap hg := by
    refine ((o.comap hτ).comap_comap_of_comp_eq _ _ (hf r).1 rfl).trans (((hf r).2 _).trans ?_)
    exact (o.comap_comap_of_comp_eq hτ (within_open W) hw rfl).trans
      ((o.comap_comap_of_comp_eq (within_open (Outer hτ)) hg hw rfl).symm)
  let P (p : A) := (p.1.1, pant (U p.1.1) p.1.2)
  have at_arm (r) (x : W) : P (f' r x) = x := Prod.ext rfl (pant_leaf _ _ x.2.le)
  have eq (r) (x : W) : -ratio (size (f' r x).1.2) = -rad τ (g x) := by
    rw [← pant_norm (U (f' r x).1.1), show (g x : Y) = τ x.1 from rfl, rad_on hτ]
    have same := congrArg (fun p : S × ℂ ↦ -ratio ‖p.2‖) (at_arm r x)
    exact same
  have lo (p : A) (h : -ratio (size p.1.2) < -(3/4)) : ∃ r x, f' r x = p := by
    have k : 3 < ‖(P p).2‖ := not_le.1 fun c ↦ by
      rw [← pant_norm (U p.1.1)] at h
      exact not_le.2 (neg_lt_neg_iff.1 h)
        ((ratio_mono (norm_nonneg _) c).trans (by norm_num [ratio]))
    obtain ⟨r, e⟩ := sheet (U p.1.1) k
    exact ⟨r, ⟨P p,k⟩, Subtype.ext (Prod.ext rfl e)⟩
  have up (p : Outer hτ) (h : -1 < -rad τ p) : ∃ x, g x = p := by
    by_cases m : (p : Y) ∈ Set.range τ
    · obtain ⟨q,hq⟩ := m
      exact ⟨⟨q,(mem_outer hτ.injective).1 (hq ▸ p.2)⟩, Subtype.ext hq⟩
    · rw [rad_off m] at h
      exact absurd h (lt_irrefl _)
  have cb : IsCompact {p : Outer hτ | -rad τ p ≤ -(4/5)} := by
    rw [Subtype.isCompact_iff]
    have d : IsCompact {p | -rad τ p ≤ -(4/5)} :=
      (isClosed_le (rad_cont hτ).neg continuous_const).isCompact
    convert d using 1
    ext p
    exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ h, fun h ↦ ⟨⟨p, over_outer hτ
      (lt_of_lt_of_le (by norm_num : (3:ℝ)/4 < 4/5) (neg_le_neg_iff.1 h))⟩, h, rfl⟩⟩
  obtain ⟨K, _, _, _, G, meet⟩ := assemble hi hg one a b agree (height_cont S)
    (g := fun p : Outer hτ ↦ -rad τ p) ((rad_cont hτ).neg.comp continuous_subtypeVal)
    eq (by norm_num : (-1:ℝ) < -(4/5)) (by norm_num : -(4/5:ℝ) < -(3/4)) lo up
    (height_compact S) cb
  have c : Continuous P := (continuous_fst.comp continuous_subtypeVal).prodMk
    (pant_cont.comp_continuous (f := fun p : A ↦ (U p.1.1,p.1.2)) (by fun_prop) fun p ↦ p.2)
  obtain ⟨d, da, db⟩ := patch G.ha G.hb G.one (fun z ↦ by
      rcases le_or_gt (G.f z) (-(4/5)) with h | h
      · obtain ⟨r,y,e⟩ := G.right z (by linarith)
        exact Or.inr ⟨(y,r),e⟩
      · exact Or.inl (G.left z (by linarith)))
    (hτ.continuous.comp c) (g := fun _ ↦ Subtype.val) (fun _ ↦ continuous_subtypeVal)
    fun p r y e ↦ by
      obtain ⟨x,rfl,rfl⟩ := (meet _ _ _).1 e
      exact congrArg τ (at_arm _ _)
  refine ⟨K, inferInstance, inferInstance, inferInstance, ⟨⟨G,d,da,db,?_⟩⟩⟩
  intro p r y e
  obtain ⟨x,rfl,rfl⟩ := (meet _ _ _).1 e
  exact congrArg (fun p : S × ℂ ↦ leaf (U p.1) r p.2) (at_arm r x).symm
namespace Trio
variable {K : Type} [TopologicalSpace K] [T2Space K]
  (T : Trio hτ o U K)
include T
omit [CompactSpace Y] in
lemma low [CompactSpace K] {t : ℝ}
    (ht : t ≤ 1) :
    Chiral.Level.sig (Germ.B T.u) (Germ.carried {z | -T.f z < t}) = 0 := by
  let W : Opens (S × ℂ) := ⟨{p | p.2 ∈ Holes ∧ ratio (size p.2) < t}, by
    have c : Continuous fun p : hole S ↦ - -ratio (size p.1.2) := (height_cont S).neg
    simp only [neg_neg] at c
    have := (hole S).isOpenEmbedding'.isOpenMap _ (isOpen_lt c (continuous_const (y := t)))
    convert this using 1
    ext p
    exact ⟨fun h ↦ ⟨⟨p,h.1⟩,h.2,rfl⟩, fun ⟨q,k,e⟩ ↦ e ▸ ⟨q.2,k⟩⟩⟩
  have sub : W ≤ hole S := fun p hp ↦ hp.1
  let i : C(W,K) := T.a.comp (nest sub)
  have hi : IsOpenEmbedding i := T.ha.comp (nest_open sub)
  have hW (p : S × ℂ) : p ∈ W ↔ bar S p ∈ W := by
    change (p.2 ∈ Holes ∧ ratio (size p.2) < t) ↔ (conj p.2 ∈ Holes ∧ ratio (size (conj p.2)) < t)
    rw [size_conj]
    refine and_congr_left fun _ ↦ ?_
    change (p.2 ≠ 1 ∧ p.2 ≠ -1) ↔ (conj p.2 ≠ 1 ∧ conj p.2 ≠ -1)
    have a : conj p.2 = 1 ↔ p.2 = 1 := by
      rw [← map_one conj, (starRingEnd ℂ).injective.eq_iff, map_one]
    have b : conj p.2 = -1 ↔ p.2 = -1 := by
      rw [← (starRingEnd ℂ).injective.eq_iff, map_neg, map_one, Complex.conj_conj]
    rw [Ne, Ne, Ne, Ne, a, b]
  have e : T.u.comap hi = (o.comap hτ).comap (within_open W) := by
    refine (T.u.comap_comap_of_comp_eq T.ha (nest_open sub) hi rfl).symm.trans ?_
    rw [T.ua]
    exact (o.comap hτ).comap_comap_of_comp_eq _ _ _ rfl
  have key := null T.u hi (keep (bar S) W hW)
    (e ▸ keep_rev (o.comap hτ) (bar S) (bar_rev _) W hW)
  have all : Set.range i = {z | -T.f z < t} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      change -T.f (T.a (nest sub p)) < t
      rw [T.fa, neg_neg]
      exact p.2.2
    · intro hz
      change -T.f z < t at hz
      obtain ⟨p,rfl⟩ := T.left z (by linarith)
      rw [T.fa, neg_neg] at hz
      exact ⟨⟨p.1,p.2,hz⟩,rfl⟩
  rwa [all] at key
lemma high [CompactSpace K] {t : ℝ} (ht : 3 / 4 ≤ t) :
    Chiral.Level.sig (Germ.B T.u) (Germ.carried {z | t < -T.f z}) =
      3 * Chiral.Level.sig (Germ.B o) (Germ.carried {k | t < rad τ k}) := by
  let W : Opens Y := ⟨{k | t < rad τ k}, isOpen_lt continuous_const (rad_cont hτ)⟩
  have sub : W ≤ Outer hτ := fun _ hk ↦ over_outer hτ (ht.trans_lt hk)
  let j (r : Fin 3) : C(W, K) := ⟨fun k ↦ T.b r (nest sub k),
    (T.hb r).continuous.comp (nest sub).continuous⟩
  have hj (r) : IsOpenEmbedding (j r) := (T.hb r).comp (nest_open sub)
  have or (r) : T.u.comap (hj r) = o.comap (within_open W) := by
    refine (T.u.comap_comap_of_comp_eq (T.hb r) (nest_open sub) (hj r) rfl).symm.trans ?_
    rw [T.ub]
    exact o.comap_comap_of_comp_eq _ _ _ rfl
  have key := triple o T.u (within_open W) hj or (fun r s rs ↦ by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨l, h⟩
    exact rs (T.one _ _ _ _ h).symm)
  have all : ⋃ r, Set.range (j r) = {z | t < -T.f z} := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, k, rfl⟩
      change t < -T.f (T.b r (nest sub k))
      rw [T.fb, neg_neg]
      exact k.2
    · intro hz
      change t < -T.f z at hz
      obtain ⟨r, x, rfl⟩ := T.right z (by linarith)
      rw [T.fb, neg_neg] at hz
      exact ⟨r, ⟨x,hz⟩,rfl⟩
  rw [all, within_range] at key
  exact key
-- The inner contributions vanish by reflection. The outside is three copies.
lemma law [CompactSpace K] :
    Chiral.Level.total (Germ.B T.u) = 3 * Chiral.Level.total (Germ.B o) := by
  have := Germ.fin o
  have := Germ.fin T.u
  obtain ⟨t, l, r, e₁, e₂⟩ := Chiral.Level.cut
    (Germ.middle_symm (Germ.vol o)) (Germ.reg o) (Germ.sections o (rad τ) (rad_cont hτ))
    (Germ.middle_symm (Germ.vol T.u)) (Germ.reg T.u)
    (Germ.sections T.u (fun z ↦ -T.f z) T.f.continuous.neg)
    (a := 3 / 4) (b := 1) (by norm_num)
  simp only [Germ.sections, Germ.levels] at e₁ e₂
  rw [tube_null hτ o r.le] at e₁
  rw [T.low hτ o r.le, T.high hτ o l.le] at e₂
  linarith
end Trio
end Chiral.Carrier
open Topology
namespace IsLocalHomeomorph
section Pullback
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
lemma pullback_snd {f : X → Y} {g : Z → Y} (hf : IsLocalHomeomorph f)
    (hg : Continuous g) : IsLocalHomeomorph (Function.Pullback.snd : f.Pullback g → Z) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun q ↦ ?_
  obtain ⟨e, he, rfl⟩ := hf q.fst
  have hfst : Continuous (Function.Pullback.fst : (⇑e).Pullback g → X) :=
    continuous_fst.comp continuous_subtypeVal
  have hsnd : Continuous (Function.Pullback.snd : (⇑e).Pullback g → Z) :=
    continuous_snd.comp continuous_subtypeVal
  have hpb (p : (⇑e).Pullback g) : e p.fst = g p.snd := p.property
  let U : Set ((⇑e).Pullback g) := Function.Pullback.fst ⁻¹' e.source
  let W : Set Z := g ⁻¹' e.target
  have hgU (p : U) : g p.val.snd ∈ e.target := hpb p.val ▸ e.map_source p.property
  have hfW (w : W) : e (e.symm (g w)) = g w := e.right_inv w.property
  let φ : U ≃ₜ W :=
    { toFun p := ⟨p.val.snd, hgU p⟩
      invFun w := ⟨⟨(e.symm (g w), w), hfW w⟩, e.map_target w.property⟩
      left_inv p := by
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
        exact (congrArg e.symm (hpb p.val)).symm.trans (e.left_inv p.property)
      right_inv _ := rfl
      continuous_toFun := (hsnd.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (((e.continuousOn_symm.comp_continuous (hg.comp continuous_subtypeVal) fun w ↦
            w.property).prodMk
          continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  refine ⟨U, (e.open_source.preimage hfst).mem_nhds he, ?_⟩
  exact ((e.open_target.preimage hg).isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding :)
end Pullback
end IsLocalHomeomorph
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti ComplexConjugate
section Unit
lemma unit_norm {c : ℂ} (h : c ^ 3 = 1) : ‖c‖ = 1 := by
  have : ‖c‖ ^ 3 = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 this
lemma unit_ne {c : ℂ} (h : c ^ 3 = 1) : c ≠ 0 := fun e ↦ by simp [e] at h
end Unit
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)}
structure Duo (π : C(X, Y)) (z w : C(X, ℂ)) : Prop where
  surj : Function.Surjective π
  ne : ∀ x, z x ≠ 0 ∨ w x ≠ 0
  move : ∀ x (c : ℂ), c ^ 3 = 1 → ∃ y, π y = π x ∧ z y = c * z x ∧ w y = c * w x
  orbit : ∀ x y, π x = π y → ∃ c : ℂ, c ^ 3 = 1 ∧ z y = c * z x ∧ w y = c * w x
  one : ∀ x y, π x = π y → z x = z y → w x = w y → x = y
structure Tube (π : C(X, Y)) (z w : C(X, ℂ)) (τ : S × ℂ → Y) : Prop where
  emb : IsOpenEmbedding τ
  off : ∀ x, π x ∉ Set.range τ → z x ≠ 0
  ray : ∀ x s q, π x = τ (s, q) → w x ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ z x = r * q * w x
  cov : IsCoveringMap π
section Lift
variable {τ : S × ℂ → Y}
abbrev Upper (π : C(X, Y)) (τ : S × ℂ → Y) : Type :=
  Function.Pullback π fun s : S ↦ τ (s, 0)
variable (T : Tube π z w τ)
open scoped unitInterval
include T
lemma low_ne (a : Upper π τ) : w a.1.1 ≠ 0 := (T.ray _ _ _ a.2).1
lemma foot_loc (hπ : IsLocalHomeomorph π) : IsLocalHomeomorph fun a : Upper π τ ↦ a.1.2 :=
  hπ.pullback_snd (g := fun s : S ↦ τ (s, 0)) (T.emb.continuous.comp (by fun_prop))
lemma lift_ex :
    ∃ L : Upper π τ × ℂ → X, IsOpenEmbedding L ∧
      (∀ p, π (L p) = τ (p.1.1.2, p.2)) ∧
      ∀ x s q, π x = τ (s, q) → ∃ a : Upper π τ, a.1.2 = s ∧ L (a, q) = x := by
  let H : C(I × (Upper π τ × ℂ), Y) :=
    ⟨fun p ↦ τ (p.2.1.1.2, (p.1 : ℝ) • p.2.2), T.emb.continuous.comp (by fun_prop)⟩
  let f : C(Upper π τ × ℂ, X) := ⟨fun p ↦ p.1.1.1, by fun_prop⟩
  have h (p) : H (0, p) = π (f p) := by simpa [H, f] using p.1.2.symm
  let J := T.cov.liftHomotopy H f h
  have j (t : I) (p) : π (J (t, p)) = τ (p.1.1.2, (t : ℝ) • p.2) :=
    congrFun (T.cov.liftHomotopy_lifts H f h) (t, p)
  have z (p) : J (0, p) = p.1.1.1 := T.cov.liftHomotopy_zero H f h p
  let L (p) := J (1, p)
  have foot (p) : π (L p) = τ (p.1.1.2, p.2) := by simp [L, j]
  have hπ := T.cov.isLocalHomeomorph
  refine ⟨L, ?_, foot, fun x s q e ↦ ?_⟩
  · have loc : IsLocalHomeomorph (π ∘ L) := by
      rw [show π ∘ L = τ ∘ Prod.map (fun a : Upper π τ ↦ a.1.2) id from funext foot]
      exact T.emb.isLocalHomeomorph.comp
        ((foot_loc T hπ).prodMap IsOpenEmbedding.id.isLocalHomeomorph)
    refine (loc.of_comp hπ (J.continuous.comp (by fun_prop))).isOpenEmbedding_of_injective ?_
    intro p p' e
    obtain ⟨s, q⟩ := Prod.ext_iff.1
      (T.emb.injective ((foot p).symm.trans ((congrArg π e).trans (foot p'))))
    dsimp at s q
    have a : (fun t : I ↦ J (t,p)) = fun t ↦ J (t,p') := by
      refine T.cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 1 e
      exact funext fun t ↦ by simp [j, s, q]
    exact Prod.ext (Subtype.ext (Prod.ext (by simpa [z] using congrFun a 0) s)) q
  · let B : C(I, Y) := ⟨fun t ↦ τ (s, (unitInterval.symm t : ℝ) • q),
      T.emb.continuous.comp (by fun_prop)⟩
    have e₀ : B 0 = π x := by simp [B, e]
    let b := T.cov.liftPath B x e₀
    have k (t : I) : π (b (unitInterval.symm t)) = τ (s, (t : ℝ) • q) := by
      have := congrFun (T.cov.liftPath_lifts B x e₀) (unitInterval.symm t)
      simpa [b, B] using this
    let a : Upper π τ := ⟨(b (unitInterval.symm 0), s), by simpa using k 0⟩
    have u : (fun t : I ↦ J (t, (a,q))) = fun t ↦ b (unitInterval.symm t) := by
      refine T.cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (z _)
      exact funext fun t ↦ (j t _).trans (k t).symm
    refine ⟨a, rfl, (congrFun u 1).trans ?_⟩
    rw [unitInterval.symm_one]
    exact T.cov.liftPath_zero B x e₀
def lift_tube := (lift_ex T).choose
lemma lift_open : IsOpenEmbedding (lift_tube T) := (lift_ex T).choose_spec.1
lemma lift_foot (p : Upper π τ × ℂ) : π (lift_tube T p) = τ (p.1.1.2, p.2) :=
  (lift_ex T).choose_spec.2.1 p
lemma lift_all {x : X} {s : S} {q : ℂ} (h : π x = τ (s, q)) :
    ∃ a : Upper π τ, a.1.2 = s ∧ lift_tube T (a, q) = x :=
  (lift_ex T).choose_spec.2.2 _ _ _ h
lemma lift_range (x : X) : x ∈ Set.range (lift_tube T) ↔ π x ∈ Set.range τ := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, (lift_foot T p).symm⟩
  · rintro ⟨⟨s, q⟩, h⟩
    obtain ⟨a, -, e⟩ := lift_all T h.symm
    exact ⟨_, e⟩
end Lift
end Chiral.Carrier
namespace Chiral.Carrier
open TopologicalSpace Topology ComplexConjugate
section Descend
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma cube_of {π : C(X, Y)} (hπ : IsLocalHomeomorph π) (sur : Function.Surjective π)
    (s : C(X, ℂ)) (ne : ∀ x, s x ≠ 0)
    (move : ∀ x (c : ℂ), c ^ 3 = 1 → ∃ y, π y = π x ∧ s y = c * s x)
    (orbit : ∀ x y, π x = π y → ∃ c : ℂ, c ^ 3 = 1 ∧ s y = c * s x)
    (one : ∀ x y, π x = π y → s x = s y → x = y) :
    ∃ θ : C(Y, Circle), Cube θ π ⟨fun x ↦ way (s x), way_cont.comp_continuous s.continuous ne⟩ := by
  have root {c : ℂ} (h : c ^ 3 = 1) : c ≠ 0 ∧ way c ^ 3 = 1 := by
    have hc : c ≠ 0 := fun e ↦ by simp [e] at h
    refine ⟨hc, ?_⟩
    have : way c ^ 3 = way (c ^ 3) := by
      rw [pow_succ, pow_two, pow_succ, pow_two, way_mul_way (mul_ne_zero hc hc) hc,
        way_mul_way hc hc]
    rw [this, h]
    exact_mod_cast way_real one_pos
  have q : IsQuotientMap π := hπ.isOpenMap.isQuotientMap π.continuous sur
  let φ : C(X, Circle) := ⟨fun x ↦ way (s x), way_cont.comp_continuous s.continuous ne⟩
  have same (x y) (h : π x = π y) : φ x ^ 3 = φ y ^ 3 := by
    obtain ⟨c, hc, e⟩ := orbit x y h
    change way (s x) ^ 3 = way (s y) ^ 3
    rw [e, way_mul_way (root hc).1 (ne x), mul_pow, (root hc).2, one_mul]
  let ψ : C(X, Circle) := ⟨fun x ↦ φ x ^ 3, φ.continuous.pow 3⟩
  let θ : C(Y, Circle) := q.lift ψ fun x y h ↦ same x y h
  have hθ (x) : θ (π x) = φ x ^ 3 :=
    DFunLike.congr_fun (q.lift_comp ψ fun x y h ↦ same x y h) x
  refine ⟨θ, fun x ↦ (hθ x).symm, fun x y h e ↦ ?_, fun y z hz ↦ ?_⟩
  · obtain ⟨c, hc, k⟩ := orbit x y h
    have e : way (s x) = way (s y) := e
    rw [k, way_mul_way (root hc).1 (ne x)] at e
    have w1 : way c = 1 := mul_eq_right.1 e.symm
    have n : ‖c‖ = 1 := by
      have : ‖c‖ ^ 3 = 1 := by rw [← norm_pow, hc, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 this
    have : c = 1 := by rw [← way_mul c, w1, n]; simp
    exact one x y h (by rw [k, this, one_mul])
  · obtain ⟨x, rfl⟩ := sur y
    have e : (z * (φ x)⁻¹) ^ 3 = 1 := by rw [mul_pow, hz, hθ, inv_pow, mul_inv_cancel]
    obtain ⟨y, hy, k⟩ := move x ((z * (φ x)⁻¹ : Circle) : ℂ) (by exact_mod_cast congrArg Circle.coeHom e)
    refine ⟨y, hy, ?_⟩
    change way (s y) = z
    rw [k, way_mul_way (Circle.coe_ne_zero _) (ne x), way_circle]
    exact inv_mul_cancel_right _ _
end Descend
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti ComplexConjugate
section Angle
def corner (q : ℂ) : ℂ := (trunc (2 - 4 * ‖q‖) : ℂ) * q ^ 2
def kernel (q : ℂ) : ℂ :=
  q ^ 2 - 1 + (trunc (‖q‖ - 2) : ℂ) - corner (q - 1) - corner (q + 1)
lemma kernel_cont : Continuous kernel := by
  have := trunc_cont
  unfold kernel corner
  fun_prop
lemma corner_zero {q : ℂ} (h : 1 / 2 ≤ ‖q‖) : corner q = 0 := by
  rw [corner, trunc_zero (by linarith), Complex.ofReal_zero, zero_mul]
lemma corner_one {q : ℂ} (h : ‖q‖ ≤ 1 / 4) : corner q = q ^ 2 := by
  rw [corner, trunc_one (by linarith), Complex.ofReal_one, one_mul]
lemma kernel_ne {q : ℂ} (h : q ∈ Holes) : kernel q ≠ 0 := by
  have k (x y : ℂ) (e : x ≠ 0) (l : ‖x‖ ≤ 1 / 2) (m : 2 ≤ ‖x‖ + ‖y‖) :
      x * y - corner x ≠ 0 := by
    have n : y ≠ (trunc (2 - 4 * ‖x‖) : ℂ) * x := fun f ↦ by
      rw [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (trunc_nonneg _)] at m
      linarith [mul_le_of_le_one_left (norm_nonneg x) (trunc_le (2 - 4 * ‖x‖))]
    rw [show x * y - corner x = x * (y - (trunc (2 - 4 * ‖x‖) : ℂ) * x) by unfold corner; ring]
    exact mul_ne_zero e (sub_ne_zero.2 n)
  have m := gap q
  have e := sub_ne_zero.2 h.1
  have f : q + 1 ≠ 0 := by simpa using sub_ne_zero.2 h.2
  rw [kernel]
  by_cases a : ‖q - 1‖ ≤ 1 / 2
  · rw [trunc_zero (by linarith [near_one q]), corner_zero (q := q + 1) (by linarith)]
    convert k _ _ e a m using 1
    push_cast
    ring
  rw [corner_zero (le_of_not_ge a)]
  by_cases b : ‖q + 1‖ ≤ 1 / 2
  · rw [trunc_zero (by linarith [near_neg q])]
    convert k (q + 1) (q - 1) f b (by linarith) using 1
    push_cast
    ring
  rw [corner_zero (le_of_not_ge b), sub_zero, sub_zero]
  rcases le_total ‖q‖ 2 with a | a
  · rw [trunc_zero (by linarith), Complex.ofReal_zero, add_zero, show q ^ 2 - 1 = (q-1)*(q+1) by ring]
    exact mul_ne_zero e f
  intro z
  have := congrArg norm (show q ^ 2 = 1 - (trunc (‖q‖ - 2) : ℂ) by linear_combination z)
  have l := norm_sub_le (1 : ℂ) (trunc (‖q‖ - 2) : ℂ)
  rw [norm_pow] at this
  rw [norm_one, Complex.norm_real, Real.norm_of_nonneg (trunc_nonneg _)] at l
  nlinarith [trunc_le (‖q‖ - 2)]
def tone (r : Fin 3) (z : Circle) : Circle :=
  match r with
  | 0 => (z ^ 2)⁻¹
  | 1 => z
  | 2 => z * (way (-1))⁻¹
lemma tone_cont (r : Fin 3) : Continuous (tone r) := by
  match r with
  | 0 => exact (continuous_pow 2).inv
  | 1 => exact continuous_id
  | 2 => exact continuous_id.mul continuous_const
lemma tone_mul (r : Fin 3) {c : Circle} (h : c ^ 3 = 1) (v : Circle) :
    tone r (c * v) = c * tone r v := by
  match r with
  | 0 =>
    have : (c ^ 2)⁻¹ = c := inv_eq_of_mul_eq_one_right (by rwa [← pow_succ])
    simp [tone, mul_pow, this, mul_comm c]
  | 1 => rfl
  | 2 => exact mul_assoc _ _ _
def phaseAt (u a : Circle) (q : ℂ) : Circle :=
  a * (if ‖q‖ ≤ 2 then u else (a ^ 3)⁻¹) * (way (kernel q))⁻¹
lemma phase_mul (u a : Circle) (q : ℂ) {c : Circle} (h : c ^ 3 = 1) :
    phaseAt u (c * a) q = c * phaseAt u a q := by
  simp [phaseAt, mul_pow, h, mul_assoc]
lemma phase_leaf (u a : Circle) (r : Fin 3) {v : ℂ} (hv : 3 < ‖v‖) :
    phaseAt u a (leaf u r v) = tone r (way v * a) := by
  have vn : v ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hv)
  let d : ℂ := (3 / 4 : ℝ) * u * v⁻¹
  have l : ‖d‖ ≤ 1/4 := small_inv u hv.le
  have n : d ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) u.coe_ne_zero) (inv_ne_zero vn)
  have t : way (2 * d) = u * (way v)⁻¹ := by
    have b : way v⁻¹ = (way v)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← way_mul_way (inv_ne_zero vn) vn, inv_mul_cancel₀ vn]
      exact_mod_cast way_real one_pos)
    rw [way_mul_way two_ne_zero n]
    have e : way 2 = 1 := by exact_mod_cast way_real (by norm_num : (0:ℝ) < 2)
    unfold d
    rw [e, one_mul, way_mul_way (mul_ne_zero (by norm_num) u.coe_ne_zero)
      (inv_ne_zero vn), b, way_mul_way (by norm_num) u.coe_ne_zero,
      way_real (by norm_num), way_circle, one_mul]
  match r with
  | 0 =>
    have k : kernel v = v ^ 2 := by
      rw [kernel, trunc_one (by linarith), corner_zero (by linarith [near_one v]),
        corner_zero (by linarith [near_neg v])]
      simp
    change phaseAt u a v = ((way v * a) ^ 2)⁻¹
    rw [phaseAt, ite_eq_right (by linarith), k, pow_two, way_mul_way vn vn]
    rw [← pow_two, mul_pow, mul_inv, pow_succ a 2, mul_inv, mul_comm ((a ^ 2)⁻¹),
      ← mul_assoc a, mul_inv_cancel, one_mul, mul_comm]
  | 1 =>
    have m : ‖1 + d - 1‖ ≤ 1 / 4 := by simpa using l
    have b : ‖1 + d‖ ≤ 2 := by linarith [near_one (1 + d)]
    have k : kernel (1 + d) = 2 * d := by
      rw [kernel, trunc_zero (by linarith), corner_one m, corner_zero (by linarith [gap (1+d)])]
      push_cast
      ring
    change phaseAt u a (1 + d) = way v * a
    rw [phaseAt, ite_eq_left b, k, t]
    rw [mul_inv, inv_inv, mul_assoc a u, mul_inv_cancel_left, mul_comm]
  | 2 =>
    have m : ‖-1 + d + 1‖ ≤ 1 / 4 := by simpa using l
    have b : ‖-1 + d‖ ≤ 2 := by linarith [near_neg (-1 + d)]
    have k : kernel (-1 + d) = -1 * (2 * d) := by
      rw [kernel, trunc_zero (by linarith), corner_zero (by linarith [gap (-1+d)]), corner_one m]
      push_cast
      ring
    change phaseAt u a (-1 + d) = way v * a * (way (-1))⁻¹
    rw [phaseAt, ite_eq_left b, k, way_mul_way (by norm_num) (mul_ne_zero two_ne_zero n), t]
    rw [mul_comm (way (-1)), mul_inv, mul_inv, inv_inv, ← mul_assoc, mul_assoc a u,
      mul_inv_cancel_left, mul_comm a]
end Angle
section Ground
variable {X Y S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}
def feet (π : C(X, Y)) (τ : S × ℂ → Y) : C(Upper π τ, S) :=
  ⟨fun a ↦ a.1.2, continuous_snd.comp continuous_subtypeVal⟩
omit [T2Space X] [CompactSpace Y] [T2Space S] in
lemma upper_cpt (hτ : IsOpenEmbedding τ) : CompactSpace (Upper π τ) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (π.continuous.comp continuous_fst)
    (hτ.continuous.comp (by fun_prop))).isCompact
section Spaces
variable (D : Duo π z w) (T : Tube π z w τ)
include D in
omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
lemma feet_sur : Function.Surjective (feet π τ) := fun s ↦ by
  obtain ⟨y, hy⟩ := D.surj (τ (s, 0))
  exact ⟨⟨(y, s), hy⟩, rfl⟩
include D T in
omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
lemma twist (hπ : IsLocalHomeomorph π) :
    ∃ U : C(S, Circle), ∀ a : Upper π τ, U (feet π τ a) = ((way (w a.1.1)) ^ 3)⁻¹ := by
  have q : IsQuotientMap (feet π τ) :=
    (foot_loc T hπ).isOpenMap.isQuotientMap (feet π τ).continuous (feet_sur D)
  have cw : Continuous fun a : Upper π τ ↦ w a.1.1 := by fun_prop
  have cw : Continuous fun a : Upper π τ ↦ way (w a.1.1) :=
    way_cont.comp_continuous cw (low_ne T)
  have c₃ : Continuous fun c : Circle ↦ (c ^ 3)⁻¹ := by fun_prop
  let ψ : C(Upper π τ, Circle) := ⟨fun a ↦ ((way (w a.1.1)) ^ 3)⁻¹, c₃.comp cw⟩
  have same (a b : Upper π τ) (h : feet π τ a = feet π τ b) : ψ a = ψ b := by
    have h : a.1.2 = b.1.2 := h
    have e : π a.1.1 = π b.1.1 := by
      have ha : π a.1.1 = τ (a.1.2, 0) := a.2
      have hb : π b.1.1 = τ (b.1.2, 0) := b.2
      rw [ha, hb, h]
    obtain ⟨c, hc, -, k⟩ := D.orbit _ _ e
    have wc : way c ^ 3 = 1 := by
      have : way c ^ 3 = way (c ^ 3) := by
        rw [pow_succ, pow_two, pow_succ, pow_two,
          way_mul_way (mul_ne_zero (unit_ne hc) (unit_ne hc)) (unit_ne hc),
          way_mul_way (unit_ne hc) (unit_ne hc)]
      rw [this, hc]
      exact_mod_cast way_real one_pos
    change ((way (w a.1.1)) ^ 3)⁻¹ = ((way (w b.1.1)) ^ 3)⁻¹
    rw [k, way_mul_way (unit_ne hc) (low_ne T a), mul_pow, wc, one_mul]
  exact ⟨q.lift ψ same, fun a ↦ DFunLike.congr_fun (q.lift_comp ψ same) a⟩
end Spaces
end Ground
section Pull
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}
  (D : Duo π z w) (T : Tube π z w τ) (hπ : IsLocalHomeomorph π) (U : C(S, Circle))
abbrev Up : C(Upper π τ, Circle) := U.comp (feet π τ)
lemma outer_up (x : X) : x ∈ outer (lift_tube T) ↔ π x ∈ outer τ := by
  by_cases h : x ∈ Set.range (lift_tube T)
  · obtain ⟨p, rfl⟩ := h
    rw [mem_outer (lift_open T).injective, lift_foot, mem_outer T.emb.injective]
  · exact iff_of_true (outer_off h) (outer_off (mt (lift_range T x).2 h))
end Pull
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti ComplexConjugate
section Tone
variable {X Y S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}
  (D : Duo π z w) (T : Tube π z w τ) (hπ : IsLocalHomeomorph π) (U : C(S, Circle))
  [CompactSpace (Upper π τ)]
include T in
omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] [CompactSpace (Upper π τ)] in
lemma out_ne {x : X} (h : π x ∈ outer τ) : z x ≠ 0 := by
  by_cases k : π x ∈ Set.range τ
  · obtain ⟨⟨s, q⟩, e⟩ := k
    rw [← e, mem_outer T.emb.injective] at h
    obtain ⟨hw, r, hr, k⟩ := T.ray x s q e.symm
    have : q ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) h)
    rw [k]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') this) hw
  · exact T.off x k
end Tone
variable {X Y S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}
section Square
variable {A B C C' : Type} [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B]
  [TopologicalSpace C] [T2Space C] [TopologicalSpace C'] [T2Space C']
lemma square {d : C → C'} (hd : IsLocalHomeomorph d) {i : A → C} (hi : IsOpenEmbedding i)
    {j : B → C'} (hj : IsOpenEmbedding j) {g : A → B} (hg : IsLocalHomeomorph g)
    (e : d ∘ i = j ∘ g) (u : Germ.Ori C') :
    (raise hd u).comap hi = raise hg (u.comap hj) := by
  rw [← raise_eq hi, raise_raise, raise_congr _ (hj.isLocalHomeomorph.comp hg) e,
    ← raise_raise hg hj.isLocalHomeomorph, raise_eq hj]
end Square
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti
section Cover
variable {X Y S K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
  [TopologicalSpace K] [T2Space X] [T2Space Y] [T2Space K] [T2Space S] [CompactSpace S]
  {π : C(X,Y)} {z w : C(X,ℂ)} {τ : S × ℂ → Y} (T : Tube π z w τ) {U : C(S,Circle)}
  {o : Germ.Ori Y} (G : Trio T.emb o U K)
abbrev OverJoin := Function.Pullback π G.base
def fall : C(OverJoin T G,K) := ⟨fun p ↦ p.1.2, by fun_prop⟩
omit [T2Space X] in
lemma fall_loc : IsLocalHomeomorph (fall T G) :=
  T.cov.isLocalHomeomorph.pullback_snd G.base.continuous
variable [CompactSpace (Upper π τ)]
def foot_pair (π : C(X,Y)) (τ : S × ℂ → Y) (p : hole (Upper π τ)) : hole S :=
  ⟨(feet π τ p.1.1,p.1.2),p.2⟩
def lower_point (x : Outer (lift_open T)) : Outer T.emb := ⟨π x,(outer_up T x).1 x.2⟩
def up_core (p : hole (Upper π τ)) : OverJoin T G :=
  ⟨(lift_tube T (p.1.1,pant (U (feet π τ p.1.1)) p.1.2),G.a (foot_pair π τ p)), by
    rw [lift_foot, G.core]
    rfl⟩
def up_sheet (r : Fin 3) (x : Outer (lift_open T)) : OverJoin T G :=
  ⟨(x,G.b r (lower_point T x)), (G.sheet r (lower_point T x)).symm⟩
omit [CompactSpace (Upper π τ)] [T2Space X] in
lemma core_back (x : OverJoin T G) (p) (h : G.a p = fall T G x) :
    ∃ q, up_core T G q = x ∧ foot_pair π τ q = p := by
  have hx : π x.1.1 = G.base (fall T G x) := x.2
  rw [← h,G.core] at hx
  obtain ⟨a,ha,k⟩ := lift_all T hx
  let q : hole (Upper π τ) := ⟨(a,p.1.2),p.2⟩
  have e : feet π τ a = p.1.1 := ha
  have eq : foot_pair π τ q = p := Subtype.ext (Prod.ext e rfl)
  refine ⟨q, Subtype.ext (Prod.ext ?_ ((congrArg G.a eq).trans h)), eq⟩
  change lift_tube T (a,pant (U (feet π τ a)) p.1.2) = _
  rwa [e]
lemma sheet_back (x : OverJoin T G) (r p) (h : G.b r p = fall T G x) :
    ∃ q, up_sheet T G r q = x := by
  have hx : π x.1.1 = G.base (fall T G x) := x.2
  rw [← h,G.sheet] at hx
  let q : Outer (lift_open T) := ⟨x.1.1, (outer_up T _).2 (hx ▸ p.2)⟩
  have eq : lower_point T q = p := Subtype.ext hx
  exact ⟨q,Subtype.ext (Prod.ext rfl ((congrArg (G.b r) eq).trans h))⟩
lemma trio_up :
    ∃ H : Trio (lift_open T) (raise T.cov.isLocalHomeomorph o) (Up (π := π) (τ := τ) U) (OverJoin T G),
      H.u = raise (fall_loc T G) G.u ∧ ⇑H.a = up_core T G ∧ ∀ r, ⇑(H.b r) = up_sheet T G r := by
  have hπ := T.cov.isLocalHomeomorph
  let f : Upper π τ × ℂ → S × ℂ := Prod.map (feet π τ) id
  have hf : IsLocalHomeomorph f := (foot_loc T hπ).prodMap IsOpenEmbedding.id.isLocalHomeomorph
  have hg : IsLocalHomeomorph (foot_pair π τ) :=
    IsLocalHomeomorph.of_comp (g := within (hole S))
      (hf.comp (within_open (hole (Upper π τ))).isLocalHomeomorph)
      (within_open _).isLocalHomeomorph ((hf.continuous.comp continuous_subtypeVal).subtype_mk _)
  have hj : IsLocalHomeomorph (lower_point T) :=
    IsLocalHomeomorph.of_comp (g := within (Outer T.emb))
      (hπ.comp (within_open (Outer (lift_open T))).isLocalHomeomorph)
      (within_open _).isLocalHomeomorph ((hπ.continuous.comp continuous_subtypeVal).subtype_mk _)
  have ha : IsOpenEmbedding (up_core T G) := by
    have c : Continuous (up_core T G) := by
      have d := pant_cont.comp_continuous
        (f := fun p : hole (Upper π τ) ↦ (U (feet π τ p.1.1),p.1.2)) (by fun_prop) fun p ↦ p.2
      exact (((lift_open T).continuous.comp ((continuous_fst.comp continuous_subtypeVal).prodMk d)).prodMk
        (G.a.continuous.comp hg.continuous)).subtype_mk _
    refine (IsLocalHomeomorph.of_comp (g := fall T G) (f := up_core T G)
      (G.ha.isLocalHomeomorph.comp hg) (fall_loc T G) c).isOpenEmbedding_of_injective ?_
    intro p q e
    have k : foot_pair π τ p = foot_pair π τ q :=
      G.ha.injective (congrArg (fall T G) e)
    have l := (lift_open T).injective (congrArg (fun x : OverJoin T G ↦ x.1.1) e)
    have l' : p.1.1 = q.1.1 := (Prod.ext_iff.1 l).1
    exact Subtype.ext (Prod.ext l' (congrArg (fun z : hole S ↦ z.1.2) k))
  have hb (r) : IsOpenEmbedding (up_sheet T G r) := by
    have c : Continuous (up_sheet T G r) :=
      (continuous_subtypeVal.prodMk ((G.b r).continuous.comp hj.continuous)).subtype_mk _
    refine (IsLocalHomeomorph.of_comp (g := fall T G) (f := up_sheet T G r)
      ((G.hb r).isLocalHomeomorph.comp hj) (fall_loc T G) c).isOpenEmbedding_of_injective ?_
    intro p q e
    apply Subtype.ext
    exact congrArg (fun x : OverJoin T G ↦ x.1.1) e
  have rd (x : Outer (lift_open T)) : rad τ (lower_point T x) = rad (lift_tube T) x := by
    change rad τ (π x) = _
    by_cases k : (x : X) ∈ Set.range (lift_tube T)
    · obtain ⟨p,e⟩ := k
      rw [←e, lift_foot, rad_on T.emb, rad_on (lift_open T)]
    · rw [rad_off k, rad_off (mt (lift_range T _).2 k)]
  refine ⟨⟨⟨⟨_,ha.continuous⟩, fun r ↦ ⟨_,(hb r).continuous⟩, ha, hb,
    fun r s _ _ e ↦ G.one r s _ _ (congrArg (fall T G) e),
    G.f.comp (fall T G), fun p ↦ G.fa (foot_pair π τ p), fun r x ↦
      (G.fb r (lower_point T x)).trans (congrArg Neg.neg (rd x)),
    ?_, ?_, raise (fall_loc T G) G.u, ?_, ?_⟩,
    ⟨fun x ↦ x.1.1, by fun_prop⟩, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun p r x e ↦ G.edge (foot_pair π τ p) r (lower_point T x) (congrArg (fall T G) e)⟩,
    rfl, rfl, fun _ ↦ rfl⟩
  · intro x h
    obtain ⟨p,hp⟩ := G.left (fall T G x) h
    obtain ⟨q,hq,-⟩ := core_back T G x p hp
    exact ⟨q,hq⟩
  · intro x h
    obtain ⟨r,p,hp⟩ := G.right (fall T G x) h
    exact ⟨r, sheet_back T G x r p hp⟩
  · rw [square _ ha G.ha hg rfl, G.ua, square _ (lift_open T) T.emb hf (funext (lift_foot T))]
    exact (square hf (within_open (hole (Upper π τ))) (within_open (hole S)) hg rfl _).symm
  · intro r
    rw [square _ (hb r) (G.hb r) hj rfl, G.ub]
    exact (square hπ (within_open (Outer (lift_open T))) (within_open (Outer T.emb)) hj rfl _).symm
end Cover
open Module TopologicalSpace Topology TauCeti
section CircleLaw
variable {X Y S K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
  [TopologicalSpace K] [T2Space X] [T2Space Y] [T2Space K] [T2Space S] [CompactSpace S]
  {π : C(X,Y)} {z w : C(X,ℂ)} {τ : S × ℂ → Y} (D : Duo π z w) (T : Tube π z w τ)
  {U : C(S,Circle)} {o : Germ.Ori Y} (G : Trio T.emb o U K)
  [CompactSpace (Upper π τ)]
  (H : Trio (lift_open T) (raise T.cov.isLocalHomeomorph o)
    (Up (π := π) (τ := τ) U) (OverJoin T G))
  (hU : ∀ a : Upper π τ, U (feet π τ a) = ((way (w a.1.1)) ^ 3)⁻¹)
include hU in
lemma phase_section :
    ∃ s : C(OverJoin T G,Circle),
      (∀ p, s (H.a p) = phaseAt (U (feet π τ p.1.1))
        (way (w (lift_tube T (p.1.1,pant (U (feet π τ p.1.1)) p.1.2)))) p.1.2) ∧
      ∀ r p, s (H.b r p) = tone r (way (z p)) := by
  let V := Up (π := π) (τ := τ) U
  let u (p : hole (Upper π τ)) := V p.1.1
  let x (p : hole (Upper π τ)) := lift_tube T (p.1.1,pant (u p) p.1.2)
  let f (p : hole (Upper π τ)) := phaseAt (u p) (way (w (x p))) p.1.2
  let g (r : Fin 3) (p : Outer (lift_open T)) := tone r (way (z p))
  have foot (p) : π (x p) = τ (p.1.1.1.2, pant (u p) p.1.2) := lift_foot T _
  have nz (p) : w (x p) ≠ 0 := (T.ray _ _ _ (foot p)).1
  have cf : Continuous f := by
    have d := pant_cont.comp_continuous
      (f := fun p : hole (Upper π τ) ↦ (V p.1.1,p.1.2)) (by fun_prop) fun p ↦ p.2
    have cx : Continuous x := (lift_open T).continuous.comp
      ((continuous_fst.comp continuous_subtypeVal).prodMk d)
    have cw := way_cont.comp_continuous (w.continuous.comp cx) nz
    have cq : Continuous fun p : hole (Upper π τ) ↦ p.1.2 := by fun_prop
    have cu : Continuous u := V.continuous.comp (by fun_prop)
    refine (cw.mul (continuous_if_le cq.norm continuous_const cu.continuousOn
      ((cw.pow 3).inv.continuousOn) ?_)).mul
        (way_cont.comp_continuous (kernel_cont.comp cq) (fun p ↦ kernel_ne p.2)).inv
    intro p e
    have z : pant (u p) p.1.2 = 0 := by
      rw [pant, far_zero e.le, bud_zero (by linarith [near_one p.1.2]),
        bud_zero (by linarith [near_neg p.1.2])]
      simp
    have j := foot p
    rw [z] at j
    exact hU ⟨(x p, p.1.1.1.2), j⟩
  have n (p : Outer (lift_open T)) : z p ≠ 0 := out_ne T ((outer_up T p).1 p.2)
  have cg (r) : Continuous (g r) :=
    (tone_cont r).comp (way_cont.comp_continuous (z.continuous.comp continuous_subtypeVal) n)
  have agree (p : hole (Upper π τ)) (r) (b : Outer (lift_open T))
      (e : H.a p = H.b r b) : f p = g r b := by
    let v := pant (u p) p.1.2
    have m : x p = b := (H.core p).symm.trans ((congrArg H.base e).trans (H.sheet r b))
    have l : 3 < ‖v‖ := (mem_outer (lift_open T).injective).1 (m ▸ b.2)
    have h : p.1.2 = leaf (u p) r v := H.edge p r b e
    obtain ⟨d,b₀,hb,k⟩ := T.ray _ _ _ (foot p)
    have ev : v ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) l)
    have en := Complex.ofReal_ne_zero.2 hb.ne'
    change phaseAt (u p) (way (w (x p))) p.1.2 = tone r (way (z b))
    rw [h, phase_leaf _ _ _ l, ← m, k, way_mul_way (mul_ne_zero en ev) d,
      way_mul_way en ev, way_real hb, one_mul]
  refine patch H.ha H.hb H.one (fun p ↦ ?_) cf cg agree
  by_cases k : -1 < H.f p
  · exact Or.inl (H.left p k)
  obtain ⟨r,b,e⟩ := H.right p (by linarith)
  exact Or.inr ⟨(b,r),e⟩
include D hU in
lemma joined_cube (ca : ⇑H.a = up_core T G) (cb : ∀ r, ⇑(H.b r) = up_sheet T G r) :
    ∃ (θ : C(K,Circle)) (φ : C(OverJoin T G,Circle)), Cube θ (fall T G) φ := by
  obtain ⟨s₀,sf,sg⟩ := phase_section T G H hU
  have at_core (p : OverJoin T G) (q) (e : G.a q = fall T G p) :
      s₀ p = phaseAt (U q.1.1) (way (w p.1.1)) q.1.2 := by
    obtain ⟨a,rfl,rfl⟩ := core_back T G p q e
    exact (congrArg s₀ (congrFun ca a)).symm.trans (sf a)
  have at_sheet (p : OverJoin T G) (r q) (e : G.b r q = fall T G p) :
      s₀ p = tone r (way (z p.1.1)) := by
    obtain ⟨a,rfl⟩ := sheet_back T G p r q e
    exact (congrArg s₀ (congrFun (cb r) a)).symm.trans (sg r a)
  let s : C(OverJoin T G,ℂ) := ⟨fun p ↦ s₀ p, continuous_subtypeVal.comp s₀.continuous⟩
  have ne (p) : s p ≠ 0 := (s₀ p).coe_ne_zero
  have turn {p p'} (e : fall T G p = fall T G p') {c : ℂ} (hc : c ^ 3 = 1)
      (hz : z p'.1.1 = c * z p.1.1) (hw : w p'.1.1 = c * w p.1.1) : s p' = c * s p := by
    have hc' : way c ^ 3 = 1 := by
      apply Circle.coe_injective
      rw [Circle.coe_pow, way_coe (unit_ne hc), unit_norm hc]
      simpa using hc
    suffices s₀ p' = way c * s₀ p by
      change (s₀ p' : ℂ) = c * (s₀ p : ℂ)
      rw [this, Circle.coe_mul, way_coe (unit_ne hc), unit_norm hc]
      simp
    by_cases l : -1 < G.f (fall T G p)
    · obtain ⟨q,hq⟩ := G.left _ l
      have h : π p.1.1 = τ (q.1.1, pant (U q.1.1) q.1.2) := by rw [← G.core,hq]; exact p.2
      rw [at_core p q hq, at_core p' q (hq.trans e), hw,
        way_mul_way (unit_ne hc) (T.ray _ _ _ h).1, phase_mul _ _ _ hc']
    · obtain ⟨r,q,hq⟩ := G.right (fall T G p) (by linarith)
      have h : π p.1.1 = q := by rw [← G.sheet r q,hq]; exact p.2
      have a : π p.1.1 ∈ outer τ := h ▸ q.2
      rw [at_sheet p r q hq, at_sheet p' r q (hq.trans e), hz,
        way_mul_way (unit_ne hc) (out_ne T a), tone_mul _ hc']
  have below {p p'} (e : fall T G p = fall T G p') : π p.1.1 = π p'.1.1 :=
    p.2.trans ((congrArg G.base e).trans p'.2.symm)
  have onto : Function.Surjective (fall T G) := fun k ↦ by
    obtain ⟨x,h⟩ := D.surj (G.base k)
    exact ⟨⟨(x,k),h⟩,rfl⟩
  obtain ⟨θ, h⟩ := cube_of (fall_loc T G) onto s ne (fun p c hc ↦ by
      obtain ⟨y, hy, hz, hw⟩ := D.move p.1.1 c hc
      let p' : OverJoin T G := ⟨(y,p.1.2), hy.trans p.2⟩
      exact ⟨p', rfl, turn (p := p) (p' := p') rfl hc hz hw⟩) (fun p p' e ↦ by
      obtain ⟨c, hc, hz, hw⟩ := D.orbit _ _ (below e)
      exact ⟨c, hc, turn e hc hz hw⟩) (fun p p' e k ↦ by
      obtain ⟨c, hc, hz, hw⟩ := D.orbit _ _ (below e)
      have t := turn e hc hz hw
      rw [← k] at t
      have one : c = 1 := (mul_eq_right₀ (ne p)).1 t.symm
      rw [one, one_mul] at hz hw
      exact Subtype.ext (Prod.ext (D.one _ _ (below e) hz.symm hw.symm) e))
  exact ⟨θ, _, h⟩
end CircleLaw
variable {X Y S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}
lemma Duo.law (D : Duo π z w) (T : Tube π z w τ) (hπ : IsLocalHomeomorph π)
    (o : Germ.Ori Y) :
    Chiral.Level.total (Germ.B (raise hπ o)) = 3 * Chiral.Level.total (Germ.B o) := by
  have := upper_cpt (π := π) T.emb
  obtain ⟨U, hU⟩ := twist D T hπ
  obtain ⟨K, _, _, _, ⟨G⟩⟩ := join T.emb o U
  have : CompactSpace (OverJoin T G) := isCompact_iff_compactSpace.1
    (isClosed_eq (π.continuous.comp continuous_fst) (G.base.continuous.comp continuous_snd)).isCompact
  obtain ⟨H,ue,a,b⟩ := trio_up T G
  obtain ⟨θ, φ, c⟩ := joined_cube D T G H hU a b
  have e := circle G.u _ c (raise_lifted (fall_loc T G) G.u)
  have i := G.law T.emb o
  have j := H.law (lift_open T) (raise hπ o)
  rw [ue] at j
  linarith
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti
variable {M N K : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [TopologicalSpace K] [T2Space K] [CompactSpace K]
  {π : C(N, M)} {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
  {o : Germ.Ori M}
def Meets (hπ : IsLocalHomeomorph π) (G : Model hπ o h K) (s : Fin 3 → M → N) (ρ : M → M) :
    Prop :=
  ∀ y r x, G.a y = G.b r x → h x < 1 ∧ (y : N) = s r (ρ x)
variable {hπ : IsLocalHomeomorph π} (G : Model hπ o h K)
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma sides_of (k : K) : (∃ y, G.a y = k) ∨ ∃ r x, G.b r x = k := by
  by_cases c : -1 < G.f k
  · exact Or.inl (G.left k c)
  · exact Or.inr (G.right k (by linarith [not_lt.1 c]))
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma b_inj {r t : Fin 3} {x y : upper h (-1)} (e : G.b r x = G.b t y) : x = y := by
  obtain rfl := G.one _ _ _ _ e
  exact (G.hb r).injective e
open Classical in
def crease (ρ : M → M) (k : K) : M :=
  if a : ∃ y, G.a y = k then fold h ρ (π a.choose) else
    fold h ρ ((sides_of G k).resolve_left a).choose_spec.choose
variable (F : Flat h π s) (Q : Mirror h o ρ)
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma crease_a (y : upper (h.comp π) (-1)) : crease G ρ (G.a y) = fold h ρ (π y) := by
  have a : ∃ x, G.a x = G.a y := ⟨y, rfl⟩
  rw [crease, dite_eq_left a, G.ha.injective a.choose_spec]
include F Q in
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma crease_b (m : Meets hπ G s ρ) (r : Fin 3) (x : upper h (-1)) :
    crease G ρ (G.b r x) = fold h ρ x := by
  by_cases a : ∃ y, G.a y = G.b r x
  · rw [crease, dite_eq_left a]
    obtain ⟨lt, e⟩ := m _ _ _ a.choose_spec
    have hx : (x : M) ∈ collar h := ⟨x.2, lt⟩
    rw [e, F.sec _ _ (Q.maps hx).2]
    exact fold_even Q hx
  · rw [crease, dite_eq_right a]
    exact congrArg (fun x : upper h (-1) ↦ fold h ρ x)
      (b_inj G ((sides_of G (G.b r x)).resolve_left a).choose_spec.choose_spec)
include F Q in
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma crease_cont (m : Meets hπ G s ρ) : Continuous (crease G ρ) := by
  rw [continuous_iff_continuousAt]
  intro k
  obtain ⟨y, rfl⟩ | ⟨r, x, rfl⟩ := sides_of G k
  · rw [← G.ha.continuousAt_iff]
    have : crease G ρ ∘ G.a = fun y : upper (h.comp π) (-1) ↦ fold h ρ (π y) := funext (crease_a G)
    rw [this]
    exact ((fold_cont Q).comp_continuous (π.continuous.comp continuous_subtypeVal)
      fun y ↦ y.2).continuousAt
  · rw [← (G.hb r).continuousAt_iff]
    have : crease G ρ ∘ G.b r = fun x : upper h (-1) ↦ fold h ρ x :=
      funext (crease_b G F Q m r)
    rw [this]
    exact ((fold_cont Q).comp_continuous continuous_subtypeVal fun y ↦ y.2).continuousAt
include Q in
omit [CompactSpace M] in
lemma fold_height {x : M} (hx : -1 < h x) : h (fold h ρ x) = |h x| := by
  rw [fold]
  split_ifs with c
  · exact (abs_of_nonneg c).symm
  · have c := lt_of_not_ge c
    rw [Q.odd _ ⟨hx, c.trans one_pos⟩, abs_of_neg c]
include F Q in
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma crease_height (m : Meets hπ G s ρ) (k : K) : h (crease G ρ k) = |G.f k| := by
  obtain ⟨y, rfl⟩ | ⟨r, x, rfl⟩ := sides_of G k
  · rw [crease_a, G.fa, fold_height Q y.2]
  · rw [crease_b G F Q m, G.fb, abs_neg, fold_height Q x.2]
include Q in
omit [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma fold'_inj {y x : N} (hy : -1 < h (π y)) (e : π y = π x)
    (eq : fold' F ρ y = fold' F ρ x) : y = x := by
  rw [fold', fold', e] at eq
  split_ifs at eq with c
  · exact eq
  · have lt : h (π x) < 1 := (lt_of_not_ge c).trans one_pos
    have := F.one _ _ _ (Q.maps ⟨e ▸ hy, lt⟩).2 eq
    rw [← F.name_spec (y := y) (e ▸ lt), ← F.name_spec (y := x) lt, this, e]
include Q in
omit [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma fold'_all {x : M} (hx : -1 < h x) {z : N} (e : π z = fold h ρ x) :
    ∃ y, π y = x ∧ fold' F ρ y = z := by
  rw [fold] at e
  split_ifs at e with c
  · exact ⟨z, e, by rw [fold', ite_eq_left (e.symm ▸ c)]⟩
  · have lt : h x < 1 := (lt_of_not_ge c).trans one_pos
    have lz : h (π z) < 1 := e ▸ (Q.maps ⟨hx, lt⟩).2
    refine ⟨s (F.name z) x, F.sec _ _ lt, ?_⟩
    rw [fold', F.sec _ _ lt, ite_eq_right c, F.name_eq lt, ← e, F.name_spec lz]
abbrev Sheet (ρ : M → M) : Type := Function.Pullback π (crease G ρ)
include F Q in
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma sheet_local (m : Meets hπ G s ρ) : IsLocalHomeomorph fun l : Sheet G ρ ↦ l.1.2 :=
  hπ.pullback_snd (crease_cont G F Q m)
include F Q in
omit [CompactSpace M] in
lemma sheet_cpt (m : Meets hπ G s ρ) : CompactSpace (Sheet G ρ) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (π.continuous.comp continuous_fst)
    ((crease_cont G F Q m).comp continuous_snd)).isCompact
section Count
variable (m : Meets hπ G s ρ) {σ : Fin 3 → N → N} (R : Turns π σ)
  [CompactSpace (Sheet G ρ)]
include F Q m R in
omit [CompactSpace M] [CompactSpace K] in
lemma sheet_high {t : ℝ} (ht : -1 ≤ t) :
    Chiral.Level.sig (Germ.B (raise (sheet_local G F Q m) G.u))
        (Germ.carried {l | t < G.f l.1.2}) =
      3 * Chiral.Level.sig (Germ.B (raise hπ o))
        (Germ.carried {y | t < h (π y)}) := by
  let U := upper (h.comp π) t
  let i := nest (upper_mono (h.comp π) ht)
  have lt (y : U) : -1 < h (π y) := lt_of_le_of_lt ht y.2
  have rt (r) (y : U) : π (σ r (fold' F ρ y)) = crease G ρ (G.a (i y)) := by
    rw [R.foot, crease_a, fold'_foot F Q (lt y)]
    rfl
  have ct (r) : Continuous fun y : U ↦ (σ r (fold' F ρ y), G.a (i y)) :=
    ((R.cont r).comp ((fold'_cont F hπ Q).comp_continuous continuous_subtypeVal lt)).prodMk
      (G.a.comp i).continuous
  let j (r : Fin 3) : C(U, Sheet G ρ) :=
    ⟨fun y ↦ ⟨(σ r (fold' F ρ y), G.a (i y)), rt r y⟩, (ct r).subtype_mk (rt r)⟩
  have hc : IsOpenEmbedding (G.a.comp i) := G.ha.comp (nest_open _)
  have hj (r) : IsOpenEmbedding (j r) :=
    (sheet_local G F Q m).isOpenEmbedding_of_comp (f := j r) hc (j r).continuous
  have or (r) : (raise (sheet_local G F Q m) G.u).comap (hj r) =
      (raise hπ o).comap (within_open U) := by
    have or : G.u.comap hc = (raise hπ o).comap (within_open U) := by
      rw [← G.u.comap_comap_of_comp_eq G.ha (nest_open (upper_mono (h.comp π) ht)) hc rfl, G.ua]
      exact (raise hπ o).comap_comap_of_comp_eq _ _ _ rfl
    exact (raise_comap (sheet_local G F Q m) G.u (hj r) hc).trans or
  have := triple (raise hπ o) (raise (sheet_local G F Q m) G.u) (within_open U) hj or (by
    intro r r' rs
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have e : y = x := hc.injective (congrArg (fun l : Sheet G ρ ↦ l.1.2) hy)
    subst e
    exact rs (R.one _ _ _ (congrArg (fun l : Sheet G ρ ↦ l.1.1) hy)).symm)
  have all : ⋃ r, Set.range (j r) = {l : Sheet G ρ | t < G.f l.1.2} := by
    ext l
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, y, rfl⟩
      exact lt_of_lt_of_eq y.2 (G.fa (i y)).symm
    · intro hk
      obtain ⟨y, hy⟩ := G.left l.1.2 (lt_of_le_of_lt ht hk)
      have ht : t < h (π y) := by
        rw [← G.fa, hy]
        exact hk
      obtain ⟨r, hr⟩ := R.all (fold' F ρ y) l.1.1 (by
        rw [fold'_foot F Q y.2, ← crease_a G, hy]
        exact l.2.symm)
      exact ⟨r, ⟨y, ht⟩, Subtype.ext (Prod.ext hr hy)⟩
  rw [within_range, all] at this
  exact this
include F Q m in
omit [CompactSpace M] [CompactSpace K] in
lemma sheet_low {t : ℝ} (ht : t ≤ 1) :
    Chiral.Level.sig (Germ.B (raise (sheet_local G F Q m) G.u))
        (Germ.carried {l | G.f l.1.2 < t}) =
      3 * -Chiral.Level.sig (Germ.B (raise hπ o))
        (Germ.carried {y | -t < h (π y)}) := by
  let U := upper (h.comp π) (-t)
  have lt (y : U) : -1 < h (π y) := lt_of_le_of_lt (neg_le_neg ht) y.2
  let q : C(U, upper h (-1)) := ⟨fun y ↦ ⟨π y, lt y⟩,
    (π.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hw : IsLocalHomeomorph (π ∘ within U) := hπ.comp (within_open U).isLocalHomeomorph
  have hq : IsLocalHomeomorph q :=
    IsLocalHomeomorph.of_comp (g := within (upper h (-1))) (f := q) hw
      (within_open _).isLocalHomeomorph q.continuous
  have rt (r) (y : U) : π (fold' F ρ y) = crease G ρ (G.b r (q y)) := by
    rw [crease_b G F Q m, fold'_foot F Q (lt y)]
    rfl
  have ct (r) : Continuous fun y : U ↦ (fold' F ρ y, G.b r (q y)) :=
    ((fold'_cont F hπ Q).comp_continuous continuous_subtypeVal lt).prodMk
      ((G.b r).comp q).continuous
  let j (r : Fin 3) : C(U, Sheet G ρ) :=
    ⟨fun y ↦ ⟨(fold' F ρ y, G.b r (q y)), rt r y⟩, (ct r).subtype_mk (rt r)⟩
  have hc (r) : IsLocalHomeomorph ((fun l : Sheet G ρ ↦ l.1.2) ∘ j r) :=
    (G.hb r).isLocalHomeomorph.comp hq
  have eq (r r') (x y : U) (e : j r x = j r' y) : r = r' ∧ x = y := by
    have e₂ : G.b r (q x) = G.b r' (q y) := congrArg (fun l : Sheet G ρ ↦ l.1.2) e
    obtain rfl := G.one _ _ _ _ e₂
    exact ⟨rfl, Subtype.ext (fold'_inj F Q (lt x) (congrArg Subtype.val ((G.hb r).injective e₂))
      (congrArg (fun l : Sheet G ρ ↦ l.1.1) e))⟩
  have hj (r) : IsOpenEmbedding (j r) :=
    ((hc r).of_comp (sheet_local G F Q m) (j r).continuous).isOpenEmbedding_of_injective
      fun x y e ↦ (eq r r x y e).2
  have or (r) : (raise (sheet_local G F Q m) G.u).comap (hj r) =
      (-raise hπ o).comap (within_open U) := by
    have hi := (within_open U).isLocalHomeomorph
    have hv := (within_open (upper h (-1))).isLocalHomeomorph
    calc (raise (sheet_local G F Q m) G.u).comap (hj r)
        = raise (hj r).isLocalHomeomorph (raise (sheet_local G F Q m) G.u) :=
          (raise_eq (hj r) _).symm
      _ = raise ((sheet_local G F Q m).comp (hj r).isLocalHomeomorph) G.u := raise_raise _ _ _
      _ = raise ((G.hb r).isLocalHomeomorph.comp hq) G.u := raise_congr _ _ rfl _
      _ = raise hq (raise (G.hb r).isLocalHomeomorph G.u) := (raise_raise _ _ _).symm
      _ = raise hq (raise hv (-o)) := by rw [raise_eq (G.hb r), G.ub, raise_eq (within_open _)]
      _ = raise (hv.comp hq) (-o) := raise_raise _ _ _
      _ = raise (hπ.comp hi) (-o) := raise_congr _ _ rfl _
      _ = raise hi (raise hπ (-o)) := (raise_raise _ _ _).symm
      _ = (-raise hπ o).comap (within_open U) := by rw [raise_neg, raise_eq (within_open _)]
  have := triple (-raise hπ o) (raise (sheet_local G F Q m) G.u) (within_open U) hj or (by
    intro r r' rs
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact rs (eq _ _ _ _ hy).1.symm)
  have all : ⋃ r, Set.range (j r) = {l : Sheet G ρ | G.f l.1.2 < t} := by
    ext l
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, y, rfl⟩
      exact lt_of_eq_of_lt (G.fb r _) (neg_lt.1 y.2)
    · intro hk
      obtain ⟨r, x, hx⟩ := G.right l.1.2 (lt_of_lt_of_le hk ht)
      have hk : G.f l.1.2 < t := hk
      rw [← hx, G.fb] at hk
      obtain ⟨y, hy, hz⟩ := fold'_all F Q x.2 (z := l.1.1) (by
        rw [← crease_b G F Q m r x, hx]
        exact l.2)
      refine ⟨r, ⟨y, ?_⟩, Subtype.ext (Prod.ext hz ?_)⟩
      · change -t < h (π y)
        rw [hy]
        exact neg_lt.1 hk
      · refine Eq.trans (congrArg (G.b r) (Subtype.ext ?_)) hx
        exact hy
  rw [within_range, flip, all] at this
  exact this
include F Q m R in
-- Cut all four forms at a common height where the subspaces stabilize.
-- The law on the assembled space then cancels the terms on the sheets.
lemma Model.back
    (law : Chiral.Level.total (Germ.B (raise (sheet_local G F Q m) G.u)) =
      3 * Chiral.Level.total (Germ.B G.u)) :
    Chiral.Level.total (Germ.B (raise hπ o)) = 3 * Chiral.Level.total (Germ.B o) := by
  let v := raise (sheet_local G F Q m) G.u
  have := Germ.fin o
  have := Germ.fin (raise hπ o)
  have := Germ.fin G.u
  have := Germ.fin v
  obtain ⟨t, l, r, e₁, e₂, e₃, e₄⟩ := Chiral.Level.four
    (Germ.middle_symm (Germ.vol o)) (Germ.reg o)
    (Germ.sections o (fun x ↦ -h x) h.continuous.neg)
    (Germ.middle_symm (Germ.vol (raise hπ o))) (Germ.reg (raise hπ o))
    (Germ.sections (raise hπ o) (fun y ↦ -h (π y)) (h.comp π).continuous.neg)
    (Germ.middle_symm (Germ.vol G.u)) (Germ.reg G.u)
    (Germ.sections G.u G.f G.f.continuous)
    (Germ.middle_symm (Germ.vol v)) (Germ.reg v)
    (Germ.sections v (fun l ↦ G.f l.1.2) (G.f.continuous.comp (by fun_prop)))
    (a := -1) (b := 1) (by norm_num)
  simp only [Germ.sections, Germ.levels] at e₁ e₂ e₃ e₄
  simp only [lt_neg, neg_lt (b := t)] at e₁ e₂
  rw [G.high l.le, G.low r.le] at e₃
  rw [sheet_high G F Q m R l.le, sheet_low G F Q m r.le] at e₄
  rw [F.low o hπ (by linarith)] at e₂
  change Chiral.Level.total (Germ.B v) = _ at law
  linarith
end Count
end Chiral.Carrier
namespace Chiral.Carrier
open Topology Metric RealInnerProductSpace
section Slice
variable {A B C S : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace S]
lemma slice (Θ : OpenPartialHomeomorph A (B × C)) {j : S → A} (hj : IsEmbedding j) {c : C}
    (hS : ∀ a ∈ Θ.source, (a ∈ Set.range j ↔ (Θ a).2 = c)) (a₀ : S) :
    ∃ e : OpenPartialHomeomorph S B, e.source = j ⁻¹' Θ.source ∧ ∀ a, e a = (Θ (j a)).1 := by
  classical
  let inv (b : B) : S := if h : Θ.symm (b, c) ∈ Set.range j then h.choose else a₀
  have key {b : B} (hb : (b, c) ∈ Θ.target) : j (inv b) = Θ.symm (b, c) := by
    have h : Θ.symm (b, c) ∈ Set.range j :=
      (hS _ (Θ.map_target hb)).2 (by rw [Θ.right_inv hb])
    change j (if h : Θ.symm (b, c) ∈ Set.range j then h.choose else a₀) = _
    rw [dite_eq_left h]
    exact h.choose_spec
  have pair {a : S} (ha : j a ∈ Θ.source) : ((Θ (j a)).1, c) = Θ (j a) :=
    Prod.ext rfl ((hS _ ha).1 ⟨a, rfl⟩).symm
  refine ⟨
    { toFun a := (Θ (j a)).1
      invFun := inv
      source := j ⁻¹' Θ.source
      target := {b | (b, c) ∈ Θ.target}
      map_source' a ha := by
        change ((Θ (j a)).1, c) ∈ Θ.target
        rw [pair ha]
        exact Θ.map_source ha
      map_target' b hb := by
        change j (inv b) ∈ Θ.source
        rw [key hb]
        exact Θ.map_target hb
      left_inv' a ha := by
        apply hj.injective
        have : ((Θ (j a)).1, c) ∈ Θ.target := by
          rw [pair ha]
          exact Θ.map_source ha
        rw [key this, pair ha, Θ.left_inv ha]
      right_inv' b hb := by
        rw [key hb, Θ.right_inv hb]
      open_source := Θ.open_source.preimage hj.continuous
      open_target := Θ.open_target.preimage (by fun_prop)
      continuousOn_toFun := continuous_fst.comp_continuousOn
        (Θ.continuousOn.comp hj.continuous.continuousOn fun _ h ↦ h)
      continuousOn_invFun := by
        rw [hj.isInducing.continuousOn_iff]
        refine (Θ.symm.continuousOn.comp (f := fun b : B ↦ (b, c)) (by fun_prop)
          fun _ h ↦ h).congr fun b hb ↦ ?_
        exact key hb }, rfl, fun _ ↦ rfl⟩
end Slice
variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace Y]
  {𝒜 : (V → Y) → V → Prop} {v : Y → W} {O : Set Y}
abbrev Zeros (O : Set Y) (v : Y → W) : Type := {y : Y // y ∈ O ∧ v y = 0}
lemma Move.local (A : Soft 𝒜) (hO : IsOpen O) {q : V → Y} {u : V} (h : 𝒜 q u)
    (c : ContDiffAt ℝ 1 (v ∘ q) u) {T : Y × W → Y} {F : Set Y} (m : Move v q u T F)
    (pos : q u ∈ F) (s : Zeros O v) (e : (s : Y) = q u) :
    ∃ e : OpenPartialHomeomorph (Zeros O v × W) Y, (s, 0) ∈ e.source ∧
      ∀ p ∈ e.source, e p = T (p.1, p.2) := by
  classical
  obtain ⟨G, b, G₁, hb, G₂, G₃, eq, -, bp⟩ := m
  obtain ⟨e₀, eu, he⟩ := A.emb h
  have Gu : G (u, 0) = u := G₂.self_of_nhds
  have dG := (G₁.differentiableAt one_ne_zero).hasFDerivAt
  have dv := (c.differentiableAt one_ne_zero).hasFDerivAt
  have one (x : V) : fderiv ℝ G (u, 0) (x, 0) = x := by
    have a : HasFDerivAt (fun x : V ↦ G (x, 0))
        ((fderiv ℝ G (u, 0)).comp ((ContinuousLinearMap.id ℝ V).prod 0)) u :=
      dG.comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const (0 : W) u))
    have b : HasFDerivAt (fun x : V ↦ G (x, 0)) (ContinuousLinearMap.id ℝ V) u :=
      (hasFDerivAt_id u).congr_of_eventuallyEq G₂
    have := DFunLike.congr_fun (a.unique b) x
    simpa using this
  let Ψ (p : V × W) : V × W := (G p, (v ∘ q) p.1)
  let L : V × W →L[ℝ] V × W :=
    (fderiv ℝ G (u, 0)).prod ((fderiv ℝ (v ∘ q) u).comp (ContinuousLinearMap.fst ℝ V W))
  have Ψ₁ : ContDiffAt ℝ 1 Ψ (u, 0) :=
    G₁.prodMk (ContDiffAt.comp (u, (0 : W)) (g := v ∘ q) c contDiffAt_fst)
  have Ψ₂ : HasFDerivAt Ψ L (u, 0) :=
    dG.prodMk (HasFDerivAt.comp (u, (0 : W)) (g := v ∘ q) dv hasFDerivAt_fst)
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, d⟩ hx
    have a : fderiv ℝ G (u, 0) (x, d) = 0 := congrArg Prod.fst hx
    have b : fderiv ℝ (v ∘ q) u x = 0 := congrArg Prod.snd hx
    have vG : HasFDerivAt ((v ∘ q) ∘ G)
        ((fderiv ℝ (v ∘ q) u).comp (fderiv ℝ G (u, 0))) (u, 0) :=
      HasFDerivAt.comp _ (by rwa [Gu]) dG
    have dr := (dv.comp (u, (0 : W)) hasFDerivAt_fst).add
      ((hb.differentiableAt one_ne_zero).hasFDerivAt.smul hasFDerivAt_snd)
    have h := DFunLike.congr_fun (vG.unique (dr.congr_of_eventuallyEq eq)) (x, d)
    simp [a, b] at h
    have hd : d = 0 := (smul_eq_zero.1 h.symm).resolve_left (bp pos).ne'
    subst hd
    rw [one] at a
    rw [a]
    rfl
  let L' : (V × W) ≃L[ℝ] (V × W) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  have Ψ₃ : HasFDerivAt Ψ (L' : V × W →L[ℝ] V × W) (u, 0) := by
    have : (L' : V × W →L[ℝ] V × W) = L := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [this]
    exact Ψ₂
  let P := Ψ₁.toOpenPartialHomeomorph Ψ Ψ₃ one_ne_zero
  have hP : (u, (0 : W)) ∈ P.source := Ψ₁.mem_toOpenPartialHomeomorph_source Ψ₃ one_ne_zero
  let Θ₀ : OpenPartialHomeomorph (Y × W) (Y × W) :=
    ((e₀.symm.prod (OpenPartialHomeomorph.refl W)).trans P).trans
      (e₀.prod (OpenPartialHomeomorph.refl W))
  let Good (p : Y × W) : Prop := p.1 ∈ O ∧ Θ₀ p = (T p, v p.1)
  have su : e₀ u = s := by rw [(he u eu).1, e]
  have good : ∀ᶠ p in 𝓝 ((s : Y), (0 : W)), Good p := by
    have t : Filter.Tendsto (fun p : Y × W ↦ (e₀.symm p.1, p.2)) (𝓝 ((s : Y), (0 : W)))
        (𝓝 (u, 0)) := by
      have a : ContinuousAt e₀.symm (s : Y) :=
        e₀.continuousAt_symm (su ▸ e₀.map_source eu)
      have b : ContinuousAt (fun p : Y × W ↦ (e₀.symm p.1, p.2)) ((s : Y), (0 : W)) :=
        (ContinuousAt.comp (x := ((s : Y), (0 : W))) a continuousAt_fst).prodMk continuousAt_snd
      rw [ContinuousAt] at b
      have : e₀.symm (s : Y) = u := by rw [← su, e₀.left_inv eu]
      simpa only [this] using b
    have a₁ : ∀ᶠ p in 𝓝 ((s : Y), (0 : W)), p.1 ∈ e₀.target ∧ p.1 ∈ O :=
      ((e₀.open_target.inter hO).preimage continuous_fst).mem_nhds
        ⟨su ▸ e₀.map_source eu, s.2.1⟩
    have a₂ : ∀ᶠ p in 𝓝 (u, (0 : W)), G p ∈ e₀.source :=
      G₁.continuousAt.eventually_mem (e₀.open_source.mem_nhds (Gu.symm ▸ eu))
    filter_upwards [a₁, t.eventually a₂, t.eventually G₃] with p b₁ b₂ b₃
    refine ⟨b₁.2, ?_⟩
    have b₄ : q (e₀.symm p.1) = p.1 := by
      rw [← (he _ (e₀.map_target b₁.1)).1, e₀.right_inv b₁.1]
    change (e₀ (G (e₀.symm p.1, p.2)), v (q (e₀.symm p.1))) = _
    rw [(he _ b₂).1, b₃, b₄]
  have mem : ((s : Y), (0 : W)) ∈ Θ₀.source := by
    have a : e₀.symm (s : Y) = u := by rw [← su, e₀.left_inv eu]
    have b : P (u, 0) = (u, v (q u)) := by
      change (G (u, 0), v (q u)) = _
      rw [Gu]
    simp only [Θ₀, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      OpenPartialHomeomorph.refl_source, OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage, OpenPartialHomeomorph.coe_trans,
      Function.comp_apply, OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply]
    rw [a, id, b]
    exact ⟨⟨su ▸ e₀.map_source eu, hP⟩, eu⟩
  let Θ := Θ₀.restr {p | Good p}
  have src : Θ.source = Θ₀.source ∩ interior {p | Good p} := rfl
  have sub {p} (hp : p ∈ Θ.source) : Good p := by
    have h : p ∈ Θ₀.source ∩ interior {p | Good p} := src ▸ hp
    exact interior_subset (s := {p | Good p}) h.2
  let j : Zeros O v × W → Y × W := Prod.map Subtype.val id
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  obtain ⟨f, f₁, f₂⟩ := slice Θ hj (c := (0 : W)) (fun p hp ↦ by
    have g : Good p := sub hp
    have k : (Θ p).2 = v p.1 := congrArg Prod.snd g.2
    rw [k]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.1.2.2
    · intro z
      exact ⟨(⟨p.1, g.1, z⟩, p.2), rfl⟩) (s, 0)
  refine ⟨f, ?_, fun p hp ↦ ?_⟩
  · rw [f₁]
    exact ⟨mem, mem_interior_iff_mem_nhds.2 good⟩
  · rw [f₂]
    exact congrArg Prod.fst (sub (by rwa [f₁] at hp : j p ∈ Θ.source)).2
lemma tube [T2Space Y] (A : Soft 𝒜) (hO : IsOpen O) (hF : IsCompact {y | y ∈ O ∧ v y = 0})
    (sub : ∀ y ∈ O, v y = 0 → ∃ q u, 𝒜 q u ∧ q u = y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u)) {𝒬 : Y → Y → Prop}
    (hQ : ∀ y ∈ O, v y = 0 → ∀ᶠ p in 𝓝 (y, y), 𝒬 p.1 p.2) :
    ∃ τ : Zeros O v × W → Y, IsOpenEmbedding τ ∧ (∀ s, τ (s, 0) = s) ∧
      (∀ (s : Zeros O v) c, 𝒬 s (τ (s, c))) ∧
      ∀ (s : Zeros O v) c, ∃ r : ℝ, 0 < r ∧ v (τ (s, c)) = r • c := by
  have cF : CompactSpace (Zeros O v) := isCompact_iff_compactSpace.1 hF
  obtain ⟨T, hT⟩ := exists_move (v := v) A hF fun y hy ↦ sub y hy.1 hy.2
  let τ (p : Zeros O v × W) : Y := T (p.1, p.2)
  have start (s : Zeros O v) : τ (s, 0) = s := by
    obtain ⟨q, u, a, b, -⟩ := sub s s.2.1 s.2.2
    obtain ⟨G, _, _, _, G₂, G₃, -⟩ := hT q u a
    have := G₃.self_of_nhds
    rw [G₂.self_of_nhds] at this
    change T (s, 0) = _
    rw [← b]
    exact this.symm
  have loc (s : Zeros O v) : ∃ e : OpenPartialHomeomorph (Zeros O v × W) Y, (s, 0) ∈ e.source ∧
      ∀ p ∈ e.source, e p = τ p := by
    obtain ⟨q, u, a, b, c, -⟩ := sub s s.2.1 s.2.2
    exact (hT q u a).local A hO a c (b ▸ s.2) s b.symm
  have side (s : Zeros O v) : ∀ᶠ p in 𝓝 (s, (0 : W)), ∃ r : ℝ, 0 < r ∧ v (τ p) = r • p.2 := by
    obtain ⟨q, u, a, b, -⟩ := sub s s.2.1 s.2.2
    obtain ⟨G, r, -, dr, -, g, f, -, h⟩ := hT q u a
    obtain ⟨e, eu, he⟩ := A.emb a
    have es : e u = s := ((he u eu).1.trans b)
    have t : Filter.Tendsto (fun p : Zeros O v × W ↦ (e.symm p.1, p.2)) (𝓝 (s, 0)) (𝓝 (u, 0)) := by
      have := (e.symm.continuousAt (e.map_source eu)).tendsto
      rw [e.left_inv eu, es] at this
      exact (this.comp (continuous_subtypeVal.tendsto _ |>.comp (continuous_fst.tendsto _))).prodMk_nhds
        (continuous_snd.tendsto _)
    have hr := dr.continuousAt.eventually (lt_mem_nhds (h (b ▸ s.2)))
    have et : ∀ᶠ p : Zeros O v × W in 𝓝 (s, 0), (p.1 : Y) ∈ e.target :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt.eventually_mem
        (e.open_target.mem_nhds (show (s : Y) ∈ e.target from es ▸ e.map_source eu))
    filter_upwards [t.eventually (g.and (f.and hr)), et] with p hp ht
    obtain ⟨hg, hf, hp⟩ := hp
    have k : q (e.symm p.1) = p.1 := ((he _ (e.map_target ht)).1.symm.trans (e.right_inv ht))
    refine ⟨_, hp, ?_⟩
    change q (G _) = T (q (e.symm p.1), p.2) at hg
    change v (q (G _)) = v (q (e.symm p.1)) + r _ • p.2 at hf
    rw [k] at hg hf
    rwa [hg, p.1.2.2, zero_add] at hf
  have near (s : Zeros O v) : ∀ᶠ p in 𝓝 (s, (0 : W)), 𝒬 p.1 (τ p) := by
    obtain ⟨e, he, k⟩ := loc s
    have a : ContinuousAt τ (s, 0) := (e.continuousAt he).congr
      (Filter.eventually_of_mem (e.open_source.mem_nhds he) k)
    have b : ContinuousAt (fun p : Zeros O v × W ↦ ((p.1 : Y), τ p)) (s, 0) :=
      ContinuousAt.prodMk (by fun_prop) a
    rw [ContinuousAt, start] at b
    exact b.eventually (hQ s s.2.1 s.2.2)
  have injOn : ∃ t ∈ 𝓝ˢ (Set.univ ×ˢ {(0 : W)} : Set (Zeros O v × W)), Set.InjOn τ t := by
    refine Set.InjOn.exists_mem_nhdsSet ?_ (isCompact_univ.prod isCompact_singleton) ?_ ?_
    · rintro ⟨s, c⟩ ⟨-, hc⟩ ⟨s', c'⟩ ⟨-, hc'⟩ e
      obtain rfl : c = 0 := hc
      obtain rfl : c' = 0 := hc'
      rw [start, start] at e
      rw [Subtype.ext e]
    · rintro ⟨s, c⟩ ⟨-, hc⟩
      obtain rfl : c = 0 := hc
      obtain ⟨e, he, k⟩ := loc s
      exact (e.continuousAt he).congr (Filter.eventually_of_mem (e.open_source.mem_nhds he) k)
    · rintro ⟨s, c⟩ ⟨-, hc⟩
      obtain rfl : c = 0 := hc
      obtain ⟨e, he, k⟩ := loc s
      exact ⟨e.source, e.open_source.mem_nhds he, e.injOn.congr k⟩
  obtain ⟨t, ht, injt⟩ := injOn
  let Good (s : Zeros O v) (c : W) : Prop := (∃ e : OpenPartialHomeomorph (Zeros O v × W) Y,
    (s, c) ∈ e.source ∧ ∀ p ∈ e.source, e p = τ p) ∧ (∃ r : ℝ, 0 < r ∧ v (τ (s, c)) = r • c) ∧
      𝒬 s (τ (s, c)) ∧ (s, c) ∈ t
  have good : ∀ᶠ c in 𝓝 (0 : W), ∀ s ∈ (Set.univ : Set (Zeros O v)), Good s c := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    obtain ⟨e, he, k⟩ := loc s
    have a₁ : ∀ᶠ p in 𝓝 (s, (0 : W)), p ∈ e.source := e.open_source.mem_nhds he
    have a₂ : ∀ᶠ p in 𝓝 (s, (0 : W)), p ∈ t :=
      mem_nhdsSet_iff_forall.1 ht (s, 0) ⟨Set.mem_univ _, rfl⟩
    have : ∀ᶠ p in 𝓝 (s, (0 : W)), Good p.1 p.2 := by
      filter_upwards [a₁, side s, near s, a₂] with p b₁ b₂ b₃ b₄
      exact ⟨⟨e, b₁, k⟩, b₂, b₃, b₄⟩
    rw [nhds_prod_eq] at this ⊢
    exact Filter.eventually_swap_iff.1 this
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff_ball.1 good
  let κ := OpenPartialHomeomorph.univBall (0 : W) ε
  have hκ (c : W) : κ c ∈ Metric.ball (0 : W) ε := by
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact κ.map_source (by simp [κ])
  have κ₁ : IsOpenEmbedding κ := κ.isOpenEmbedding (by simp [κ])
  have κ₂ (c : W) : ∃ r : ℝ, 0 < r ∧ κ c = r • c := by
    refine ⟨ε * (√(1 + ‖c‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp only [κ, OpenPartialHomeomorph.univBall, dite_eq_left hε]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall, smul_smul]
  let j : Zeros O v × W → Zeros O v × W := Prod.map id κ
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap κ₁
  have all (p : Zeros O v × W) : Good p.1 (κ p.2) := ball _ (hκ _) _ (Set.mem_univ _)
  refine ⟨τ ∘ j, ?_, fun s ↦ ?_, fun s c ↦ (all (s, c)).2.2.1, fun s c ↦ ?_⟩
  · refine IsLocalHomeomorph.isOpenEmbedding_of_injective (IsLocalHomeomorph.mk _ fun p ↦ ?_) ?_
    · obtain ⟨e, he, k⟩ := (all p).1
      have : Nonempty (Zeros O v × W) := ⟨p⟩
      refine ⟨(hj.toOpenPartialHomeomorph j).trans e, ?_, fun x hx ↦ ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨by simp, he⟩
      · rw [OpenPartialHomeomorph.trans_source] at hx
        exact (k _ hx.2).symm
    · intro a b e
      exact hj.injective (injt (all a).2.2.2 (all b).2.2.2 e)
  · have : κ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    change τ (s, κ 0) = s
    rw [this, start]
  · obtain ⟨r, hr, k⟩ := κ₂ c
    obtain ⟨l, hl, e⟩ := (all (s, c)).2.1
    refine ⟨l * r, mul_pos hl hr, ?_⟩
    change v (τ (s, κ c)) = _
    rw [e, k, smul_smul]
end Chiral.Carrier
namespace Chiral.Carrier
open Topology
variable {V M K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [TopologicalSpace K] {𝒜 : (V → M) → V → Prop}
def Over (𝒜 : (V → M) → V → Prop) (𝒥 : Set (OpenPartialHomeomorph K M)) (q : V → K) (u : V) :
    Prop :=
  ∃ p, ∃ J ∈ 𝒥, 𝒜 p u ∧ p u ∈ J.target ∧ ∀ᶠ x in 𝓝 u, q x = J.symm (p x)
omit [FiniteDimensional ℝ V] in
lemma Fits.congr {φ ψ : M → M} {x : M} (A : Soft 𝒜) (h : Fits 𝒜 φ x) (e : φ =ᶠ[𝓝 x] ψ) :
    Fits 𝒜 ψ x := by
  obtain ⟨q, u, q', u', g, a, rfl, c, d, k, l, m⟩ := h
  refine ⟨q, u, q', u', g, a, rfl, c, d.trans e.self_of_nhds, k, l, ?_⟩
  filter_upwards [m, (A.cont a).eventually e] with t a b
  rw [a, b]
omit [FiniteDimensional ℝ V] [TopologicalSpace M] in
lemma Fits.refl {q : V → M} {u : V} (h : 𝒜 q u) : Fits 𝒜 id (q u) :=
  ⟨q, u, q, u, id, h, rfl, h, rfl, contDiffAt_id, rfl, Filter.Eventually.of_forall fun _ ↦ rfl⟩
omit [FiniteDimensional ℝ V] in
lemma Fits.read (A : Soft 𝒜) {φ : M → M} {q q' : V → M} {u u' : V} (h : Fits 𝒜 φ (q u))
    (a : 𝒜 q u) (b : 𝒜 q' u') (e : q' u' = φ (q u)) :
    ∃ g : V → V, ContDiffAt ℝ 1 g u ∧ g u = u' ∧ ∀ᶠ t in 𝓝 u, q' (g t) = φ (q t) := by
  obtain ⟨p, x, p', x', g, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  obtain ⟨i, i₁, i₂, i₃⟩ := A.join a h₁ h₂.symm
  obtain ⟨j, j₁, j₂, j₃⟩ := A.join h₃ b (h₄.trans e.symm)
  have g₁ : ContDiffAt ℝ 1 (g ∘ i) u := ContDiffAt.comp u (by rw [i₂]; exact h₅) i₁
  have t₁ : Filter.Tendsto i (𝓝 u) (𝓝 x) := i₂ ▸ i₁.continuousAt.tendsto
  have t₂ : Filter.Tendsto (g ∘ i) (𝓝 u) (𝓝 x') := by
    have := g₁.continuousAt.tendsto
    rwa [Function.comp_apply, i₂, h₆] at this
  refine ⟨j ∘ g ∘ i, ContDiffAt.comp u (by rw [Function.comp_apply, i₂, h₆]; exact j₁) g₁, ?_, ?_⟩
  · simp only [Function.comp_apply, i₂, h₆, j₂]
  · filter_upwards [i₃, t₁.eventually h₇, t₂.eventually j₃] with t a b c
    change q' (j (g (i t))) = _
    rw [show q' (j (g (i t))) = p' (g (i t)) from c, b, a]
omit [FiniteDimensional ℝ V] in
lemma soft_over (A : Soft 𝒜) {𝒥 : Set (OpenPartialHomeomorph K M)}
    (h : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ k ∈ J.source, k ∈ J'.source → (∃ q u, 𝒜 q u ∧ q u = J k) →
      Fits 𝒜 (fun x ↦ J' (J.symm x)) (J k)) : Soft (Over 𝒜 𝒥) where
  emb := by
    rintro q u ⟨p, J, hJ, a, b, c⟩
    obtain ⟨e, eu, he⟩ := A.emb a
    let S : Set V := {x | q x = J.symm (p x)}
    refine ⟨(e.trans J.symm).restr S, ⟨⟨eu, ?_⟩, mem_interior_iff_mem_nhds.2 c⟩, fun x hx ↦ ?_⟩
    · change e u ∈ J.target
      rw [(he u eu).1]
      exact b
    · obtain ⟨⟨x₁, x₂⟩, x₃⟩ := hx
      have x₂ : e x ∈ J.target := x₂
      rw [(he x x₁).1] at x₂
      refine ⟨?_, p, J, hJ, (he x x₁).2, x₂, mem_interior_iff_mem_nhds.1 x₃⟩
      change J.symm (e x) = q x
      rw [(he x x₁).1]
      exact (interior_subset (s := S) x₃ : q x = _).symm
  join := by
    rintro q u q' u' ⟨p, J, hJ, a, b, c⟩ ⟨p', J', hJ', a', b', c'⟩ e
    have e₁ : q u = J.symm (p u) := c.self_of_nhds
    have e₂ : q' u' = J'.symm (p' u') := c'.self_of_nhds
    have s₁ : q u ∈ J.source := e₁ ▸ J.map_target b
    have s₂ : q u ∈ J'.source := by
      rw [e, e₂]
      exact J'.map_target b'
    have k₁ : J (q u) = p u := by rw [e₁, J.right_inv b]
    have k₂ : J' (q u) = p' u' := by rw [e, e₂, J'.right_inv b']
    have f := h J hJ J' hJ' (q u) s₁ s₂ ⟨p, u, a, k₁.symm⟩
    rw [k₁] at f
    obtain ⟨g, g₁, g₂, g₃⟩ := f.read A a a' (by rw [← e₁, k₂])
    refine ⟨g, g₁, g₂, ?_⟩
    have t : Filter.Tendsto g (𝓝 u) (𝓝 u') := g₂ ▸ g₁.continuousAt.tendsto
    have n₁ : ∀ᶠ x in 𝓝 u, p x ∈ J.target := (A.cont a).eventually_mem (J.open_target.mem_nhds b)
    have n₂ : ∀ᶠ x in 𝓝 u, J.symm (p x) ∈ J'.source := by
      have : ContinuousAt (fun x ↦ J.symm (p x)) u := (J.continuousAt_symm b).comp (A.cont a)
      exact this.eventually_mem (J'.open_source.mem_nhds (e₁ ▸ s₂))
    filter_upwards [c, t.eventually c', g₃, n₁, n₂] with x x₁ x₂ x₃ x₄ x₅
    rw [x₂, x₃, J'.left_inv x₅, x₁]
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti ComplexConjugate
variable {M N K V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {π : C(N, M)} {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
  {o : Germ.Ori M} {σ : Fin 3 → N → N}
  {𝒜 : (V → M) → V → Prop} {z w : C(N, ℂ)} {v : M → ℂ} {ω : ℂ}
structure Local (π : C(N, M)) (h : C(M, ℝ)) (ρ : M → M) (σ : Fin 3 → N → N) (ω : ℂ)
    (𝒜 : (V → M) → V → Prop) (z w : C(N, ℂ)) (v : M → ℂ) : Prop where
  soft : Soft 𝒜
  surj : Function.Surjective π
  turns : Turns π σ
  root : IsPrimitiveRoot ω 3
  turn_z : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y
  turn_w : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y
  ne : ∀ y, 0 ≤ h (π y) → z y ≠ 0 ∨ w y ≠ 0
  quot : ∀ y, v (π y) = z y / w y
  reg : ∀ y, 0 ≤ h (π y) → z y = 0 → ∃ q u, 𝒜 q u ∧ q u = π y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
    Function.Surjective (fderiv ℝ (v ∘ q) u)
  wall : ∀ y, h (π y) = 0 → z y = 0 → ∀ᶠ x in 𝓝 (π y), Fits 𝒜 ρ x ∧ v (ρ x) = v x
namespace Local
variable (H : Local π h ρ σ ω 𝒜 z w v)
include H
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma pow_ne (j : ℕ) : ω ^ j ≠ 0 := pow_ne_zero _ (H.root.ne_zero (by norm_num))
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma pow_root (j : ℕ) : (ω ^ j) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, H.root.pow_eq_one, one_pow]
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma pow_inj {i j : Fin 3} (e : ω ^ (i : ℕ) = ω ^ (j : ℕ)) : i = j :=
  Fin.ext (H.root.pow_inj i.2 j.2 e)
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma duo {K' : Type} [TopologicalSpace K'] {c : K' → M} (hc : ∀ k, 0 ≤ h (c k))
    {πL : C(Function.Pullback π c, K')} (e : ∀ l, πL l = l.1.2) {zL wL : C(Function.Pullback π c, ℂ)}
    (hz : ∀ l, zL l = z l.1.1) (hw : ∀ l, wL l = w l.1.1) : Duo πL zL wL := by
  refine ⟨fun k ↦ ?_, fun l ↦ ?_, fun l a ha ↦ ?_, fun l l' k ↦ ?_, fun l l' k k₁ k₂ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := H.surj (c k)
    exact ⟨⟨(y, k), hy⟩, e _⟩
  · rw [hz, hw]
    refine H.ne _ ?_
    rw [show π l.1.1 = c l.1.2 from l.2]
    exact hc _
  · obtain ⟨j, hj, rfl⟩ := H.root.eq_pow_of_pow_eq_one ha
    refine ⟨⟨(σ ⟨j, hj⟩ l.1.1, l.1.2), (H.turns.foot _ _).trans l.2⟩, ?_, ?_, ?_⟩
    · rw [e, e]
    · rw [hz, hz, H.turn_z]
    · rw [hw, hw, H.turn_w]
  · rw [e, e] at k
    obtain ⟨j, hj⟩ := H.turns.all l.1.1 l'.1.1 (by
      rw [show π l.1.1 = c l.1.2 from l.2, show π l'.1.1 = c l'.1.2 from l'.2, k])
    exact ⟨ω ^ (j : ℕ), H.pow_root _, by rw [hz, hz, ← hj, H.turn_z],
      by rw [hw, hw, ← hj, H.turn_w]⟩
  · rw [e, e] at k
    obtain ⟨j, hj⟩ := H.turns.all l.1.1 l'.1.1 (by
      rw [show π l.1.1 = c l.1.2 from l.2, show π l'.1.1 = c l'.1.2 from l'.2, k])
    obtain ⟨i, hi⟩ := H.turns.all l.1.1 l.1.1 rfl
    have ij : ω ^ (i : ℕ) = ω ^ (j : ℕ) := by
      rw [hz, hz] at k₁
      rw [hw, hw] at k₂
      have a := H.turn_z i l.1.1
      have b := H.turn_w i l.1.1
      have a' := H.turn_z j l.1.1
      have b' := H.turn_w j l.1.1
      rw [hi] at a b
      rw [hj] at a' b'
      have : z l.1.1 ≠ 0 ∨ w l.1.1 ≠ 0 := by
        refine H.ne _ ?_
        rw [show π l.1.1 = c l.1.2 from l.2]
        exact hc _
      rcases this with t | t
      · exact mul_right_cancel₀ t (by rw [← a, ← a', k₁])
      · exact mul_right_cancel₀ t (by rw [← b, ← b', k₂])
    have : l.1.1 = l'.1.1 := by rw [← hi, ← hj, H.pow_inj ij]
    exact Subtype.ext (Prod.ext this k)
end Local
section Glued
variable {hπ : IsLocalHomeomorph π} (G : Model hπ o h K)
def Good (𝒜 : (V → M) → V → Prop) (ρ : M → M) (x : M) : Prop := Fits 𝒜 ρ x ∧ Fits 𝒜 ρ (ρ x)
def Leaf (𝒜 : (V → M) → V → Prop) (ρ : M → M) (i : Bool) (k : K) (x : M) : Prop :=
  if 0 < G.f k then
    if i then x = crease G ρ k else
      Good 𝒜 ρ x ∧ ρ x = crease G ρ k ∧ ρ (crease G ρ k) = x
  else i = false ∧ x = crease G ρ k
def Leaves (𝒜 : (V → M) → V → Prop) (ρ : M → M) : Set (OpenPartialHomeomorph K M) :=
  {J | ∃ i, ∀ k ∈ J.source, Leaf G 𝒜 ρ i k (J k)}
variable (F : Flat h π s) (Q : Mirror h o ρ) (m : Meets hπ G s ρ)
omit [CompactSpace M] [CompactSpace N] [CompactSpace K] [FiniteDimensional ℝ V] in
lemma leaves_fit (A : Soft 𝒜) : Soft (Over 𝒜 (Leaves G 𝒜 ρ)) := by
  refine soft_over A fun J ⟨i, hJ⟩ J' ⟨j, hJ'⟩ k h₁ h₂ ⟨q, u, a, e⟩ ↦ ?_
  have pair {l : K} (hl : l ∈ J.source) (hl' : l ∈ J'.source) :
      J' l = (if i = j then id else ρ) (J l) ∧ (i ≠ j → Fits 𝒜 ρ (J l)) := by
    have s := hJ l hl
    have t := hJ' l hl'
    by_cases p : 0 < G.f l
    · cases i <;> cases j <;> simp [Leaf, p, Good] at s t ⊢ <;> grind
    · simp [Leaf, p] at s t
      simp [s.1, t.1, s.2, t.2]
  have f : Fits 𝒜 (if i = j then id else ρ) (J k) := by
    split
    · rw [← e]; exact Fits.refl a
    · exact (pair h₁ h₂).2 ‹_›
  refine f.congr A ?_
  have n : J k ∈ J.target := J.map_source h₁
  have m := (J.continuousAt_symm n).eventually_mem
    (J'.open_source.mem_nhds (show J.symm (J k) ∈ J'.source by rwa [J.left_inv h₁]))
  filter_upwards [J.open_target.mem_nhds n, m] with x hx tx
  rw [(pair (J.map_target hx) tx).1, J.right_inv hx]
variable (H : Local π h ρ σ ω 𝒜 z w v)
omit [T2Space M] [CompactSpace M] [T2Space K] [CompactSpace K] [FiniteDimensional ℝ V] in
lemma chart_of (A : Soft 𝒜) {𝒥 : Set (OpenPartialHomeomorph K M)} {J : OpenPartialHomeomorph K M}
    (hJ : J ∈ 𝒥) {k : K} (hk : k ∈ J.source) {q : V → M} {u : V} (a : 𝒜 q u) (e : q u = J k)
    {v : M → ℂ} {v' : K → ℂ} (c : ContDiffAt ℝ 1 (v ∘ q) u)
    (d : Function.Surjective (fderiv ℝ (v ∘ q) u)) (near : ∀ᶠ l in 𝓝 k, v' l = v (J l)) :
    ∃ q u, Over 𝒜 𝒥 q u ∧ q u = k ∧ ContDiffAt ℝ 1 (v' ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v' ∘ q) u) := by
  have t : q u ∈ J.target := e ▸ J.map_source hk
  have e' : J.symm (q u) = k := by rw [e, J.left_inv hk]
  have ct : Filter.Tendsto (fun x ↦ J.symm (q x)) (𝓝 u) (𝓝 k) := by
    have : ContinuousAt (fun x ↦ J.symm (q x)) u := (J.continuousAt_symm t).comp (A.cont a)
    rwa [ContinuousAt, e'] at this
  have eq : v' ∘ (fun x ↦ J.symm (q x)) =ᶠ[𝓝 u] v ∘ q := by
    filter_upwards [ct.eventually near, (A.cont a).eventually_mem (J.open_target.mem_nhds t)]
      with x h₁ h₂
    simp only [Function.comp_apply, h₁, J.right_inv h₂]
  refine ⟨fun x ↦ J.symm (q x), u, ⟨q, J, hJ, a, t, Filter.Eventually.of_forall fun _ ↦ rfl⟩, e',
    c.congr_of_eventuallyEq eq, ?_⟩
  rw [eq.fderiv_eq]
  exact d
include F Q m H in
omit [FiniteDimensional ℝ V] [CompactSpace M] [CompactSpace N] [CompactSpace K] in
lemma glued_reg {k : K} (hk : ∃ y, π y = crease G ρ k ∧ z y = 0) :
    ∃ q u, Over 𝒜 (Leaves G 𝒜 ρ) q u ∧ q u = k ∧ ContDiffAt ℝ 1 ((v ∘ crease G ρ) ∘ q) u ∧
      Function.Surjective (fderiv ℝ ((v ∘ crease G ρ) ∘ q) u) := by
  obtain ⟨y, hy, hz⟩ := hk
  have h₀ : 0 ≤ h (π y) := by
    rw [hy, crease_height G F Q m]
    exact abs_nonneg _
  obtain ⟨q, u, a, b, c, d⟩ := H.reg y h₀ hz
  have via {B : Type} [TopologicalSpace B] {i : B → K} (hi : IsOpenEmbedding i)
      {p : B → M} (hp : IsLocalHomeomorph p) (t : B) (r : Bool)
      (ek : i t = k) (et : p t = crease G ρ k)
      (h : ∀ᶠ s in 𝓝 t, Leaf G 𝒜 ρ r (i s) (p s) ∧ v (crease G ρ (i s)) = v (p s)) :
      ∃ q u, Over 𝒜 (Leaves G 𝒜 ρ) q u ∧ q u = k ∧ ContDiffAt ℝ 1 ((v ∘ crease G ρ) ∘ q) u ∧
        Function.Surjective (fderiv ℝ ((v ∘ crease G ρ) ∘ q) u) := by
    have : Nonempty B := ⟨t⟩
    obtain ⟨e, he, ep⟩ := hp t
    let L := (hi.toOpenPartialHomeomorph i).symm.trans e
    have ti : i t ∈ L.source := by
      refine ⟨by simp, ?_⟩
      change (hi.toOpenPartialHomeomorph i).symm (i t) ∈ e.source
      rw [hi.toOpenPartialHomeomorph_left_inv]
      exact he
    have li (s : B) : L (i s) = p s := by
      change e ((hi.toOpenPartialHomeomorph i).symm (i s)) = _
      rw [hi.toOpenPartialHomeomorph_left_inv]
      exact (congrFun ep s).symm
    let S : Set K := {l | Leaf G 𝒜 ρ r l (L l) ∧ v (crease G ρ l) = v (L l)}
    let J := L.restr S
    have hJ : J ∈ Leaves G 𝒜 ρ :=
      ⟨r, fun _ h ↦ (interior_subset (s := S) h.2).1⟩
    have mk : k ∈ J.source := by
      rw [← ek]
      refine ⟨ti, mem_interior_iff_mem_nhds.2 ?_⟩
      rw [← hi.map_nhds_eq]
      exact Filter.eventually_map.2 (h.mono fun s hs ↦ by simp only [li]; exact hs)
    refine chart_of H.soft hJ mk a ?_ c d ?_
    · change q u = L k
      rw [b, hy, ← et, ← ek, li]
    · exact Filter.eventually_of_mem (J.open_source.mem_nhds mk)
        fun _ h ↦ (interior_subset (s := S) h.2).2
  by_cases pos : 0 < G.f k
  · obtain ⟨y₀, rfl⟩ := G.left k (by linarith)
    have hc := hπ.comp (within_open (upper (h.comp π) (-1))).isLocalHomeomorph
    refine via G.ha hc y₀ true rfl ?_ ?_
    · rw [G.fa] at pos
      rw [crease_a, fold, ite_eq_left pos.le]
      rfl
    · have n := (isOpen_lt (continuous_const (y := (0 : ℝ))) (G.f.continuous.comp G.ha.continuous)).mem_nhds (x := y₀) pos
      filter_upwards [n] with t ht
      change 0 < G.f (G.a t) at ht
      simp only [Leaf, ite_eq_left ht, ite_true, crease_a, fold, ite_eq_left ((G.fa t) ▸ ht : 0 < h (π t)).le]
      exact ⟨rfl, rfl⟩
  · obtain ⟨r, x, rfl⟩ := G.right k (by linarith)
    have hx : 0 ≤ h x := by rw [G.fb] at pos; linarith
    have cx : crease G ρ (G.b r x) = x := by
      rw [crease_b G F Q m, fold, ite_eq_left hx]
    refine via (G.hb r) (within_open (upper h (-1))).isLocalHomeomorph x false rfl cx.symm ?_
    have near : 0 = h x → ∀ᶠ t in 𝓝 (x : M), Good 𝒜 ρ t ∧ v (ρ t) = v t := by
      intro h₁
      have hy' : π y = x := hy.trans cx
      have wl := H.wall y (by rw [hy', ← h₁]) hz
      rw [hy'] at wl
      have ct : Filter.Tendsto ρ (𝓝 (x : M)) (𝓝 (x : M)) := by
        have hxc : (x : M) ∈ collar h := ⟨x.2, show h x < 1 by linarith⟩
        have := (Q.cont.continuousAt ((collar h).isOpen.mem_nhds hxc)).tendsto
        rwa [Q.fix _ h₁.symm] at this
      filter_upwards [wl, ct.eventually wl] with t h₂ h₃
      exact ⟨⟨h₂.1, h₃.1⟩, h₂.2⟩
    have n : ∀ᶠ t : upper h (-1) in 𝓝 x, h t < 0 → Good 𝒜 ρ t ∧ v (ρ t) = v t := by
      rcases eq_or_lt_of_le hx with h₁ | h₁
      · exact (continuousAt_subtypeVal.eventually (near h₁)).mono fun _ h _ ↦ h
      · have p : ∀ᶠ t : upper h (-1) in 𝓝 x, 0 < h t :=
          (isOpen_lt continuous_const (h.continuous.comp continuous_subtypeVal)).mem_nhds h₁
        exact p.mono fun _ h g ↦ False.elim (lt_asymm h g)
    filter_upwards [n] with t ht
    change Leaf G 𝒜 ρ false (G.b r t) t ∧ _ = v t
    rw [Leaf, G.fb, crease_b G F Q m, fold]
    by_cases ht' : h t < 0
    · have eq := Q.inv _ (show (t : M) ∈ collar h from ⟨t.2, ht'.trans zero_lt_one⟩)
      simp [ht', ht'.not_ge, eq, (ht ht').1, (ht ht').2]
    · simp [ht', not_lt.1 ht']
end Glued

-- Restrict to points where the denominator is nonzero on every sheet.
-- On this open set the quotient vanishes precisely over a zero of the numerator.
omit [CompactSpace M] [T2Space N] [T2Space K] [FiniteDimensional ℝ V] in
private lemma zero_region (H : Local π h ρ σ ω 𝒜 z w v)
    {c : K → M} (hc : Continuous c) (pos : ∀ k, 0 ≤ h (c k)) :
    let O := {k | ∀ y, π y = c k → w y ≠ 0}
    IsOpen O ∧ IsCompact {k | k ∈ O ∧ v (c k) = 0} ∧
      ∀ k, (k ∈ O ∧ v (c k) = 0) ↔ ∃ y, π y = c k ∧ z y = 0 := by
  let O := {k | ∀ y, π y = c k → w y ≠ 0}
  have im (f : C(N, ℂ)) : IsClosed {k | ∃ y, π y = c k ∧ f y = 0} := by
    have a : IsClosed {y | f y = 0} := isClosed_eq f.continuous continuous_const
    simpa only [Set.preimage, Set.image, Set.mem_ofPred_eq, and_comm] using
      (a.isCompact.image π.continuous).isClosed.preimage hc
  have zero (k) : (k ∈ O ∧ v (c k) = 0) ↔ ∃ y, π y = c k ∧ z y = 0 := by
    constructor
    · rintro ⟨hk,e⟩
      obtain ⟨y, hy⟩ := H.surj (c k)
      rw [← hy, H.quot] at e
      exact ⟨y,hy,(div_eq_zero_iff.1 e).resolve_right (hk y hy)⟩
    · rintro ⟨y, hy, hz⟩
      refine ⟨fun y' hy' hw' ↦ ?_, by rw [← hy, H.quot, hz, zero_div]⟩
      obtain ⟨j, rfl⟩ := H.turns.all y y' (hy.trans hy'.symm)
      rw [H.turn_w] at hw'
      exact (H.ne y (by rw [hy]; exact pos k)).elim (fun t ↦ t hz) fun t ↦
        t ((mul_eq_zero.1 hw').resolve_left (H.pow_ne _))
  refine ⟨?_, ?_, zero⟩
  · convert (im w).isOpen_compl using 1
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_and]
  · convert (im z).isCompact using 1
    exact Set.ext zero

-- A regular zero set supplies the required tube. The lifted orientation is
-- determined by the projection, so only the embedding and its phase enter.
lemma Local.law {o : Germ.Ori M} (H : Local π h ρ σ ω 𝒜 z w v)
    (hπ : IsLocalHomeomorph π) (F : Flat h π s) (Q : Mirror h o ρ) :
    Chiral.Level.total (Germ.B (raise hπ o)) =
      3 * Chiral.Level.total (Germ.B o) := by
  obtain ⟨K, _, _, _, G, m⟩ := build_meet F hπ Q
  have := sheet_cpt G F Q m
  have cc := crease_cont G F Q m
  have pos (k : K) : 0 ≤ h (crease G ρ k) := by
    rw [crease_height G F Q m]
    exact abs_nonneg _
  refine G.back F Q m H.turns ?_
  let πL : C(Sheet G ρ, K) := ⟨fun l ↦ l.1.2, by fun_prop⟩
  let zL : C(Sheet G ρ, ℂ) := ⟨fun l ↦ z l.1.1, by fun_prop⟩
  let wL : C(Sheet G ρ, ℂ) := ⟨fun l ↦ w l.1.1, by fun_prop⟩
  have D : Duo πL zL wL := H.duo pos (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
  let v' : K → ℂ := v ∘ crease G ρ
  let O : Set K := {k | ∀ y, π y = crease G ρ k → w y ≠ 0}
  obtain ⟨hO, hF, zero⟩ := zero_region H cc pos
  have sub : ∀ k ∈ O, v' k = 0 → ∃ q u, Over 𝒜 (Leaves G 𝒜 ρ) q u ∧ q u = k ∧
      ContDiffAt ℝ 1 (v' ∘ q) u ∧ Function.Surjective (fderiv ℝ (v' ∘ q) u) :=
    fun k h₁ h₂ ↦ glued_reg G F Q m H ((zero k).1 ⟨h₁,h₂⟩)
  have A := leaves_fit G (ρ := ρ) H.soft
  obtain ⟨τ, t₁, t₂, t₃, t₄⟩ := tube (O := O) (v := v') A hO hF sub
    (𝒬 := fun _ k ↦ k ∈ O)
    fun k hk _ ↦ continuous_snd.continuousAt.eventually_mem (hO.mem_nhds hk)
  have : CompactSpace (Zeros O v') := isCompact_iff_compactSpace.1 hF
  have nw (l : Sheet G ρ) (p : Zeros O v' × ℂ) (e : πL l = τ p) : wL l ≠ 0 := by
    exact t₃ p.1 p.2 l.1.1 (by rw [← e]; exact l.2)
  have T : Tube πL zL wL τ := by
    refine ⟨t₁, fun l h e ↦ ?_, fun l s q e ↦ ?_, isLocalHomeomorph_iff_isCoveringMap.1 (sheet_local G F Q m)⟩
    · have : ∃ y, π y = crease G ρ (πL l) ∧ z y = 0 := ⟨l.1.1, l.2, e⟩
      exact h ⟨(⟨πL l, (zero _).2 this⟩, 0), t₂ _⟩
    · have k : v' (πL l) = zL l / wL l := by
        change v (crease G ρ l.1.2) = _
        rw [← l.2]
        exact H.quot _
      obtain ⟨r, hr, eq⟩ := t₄ s q
      rw [← e, k, Complex.real_smul] at eq
      exact ⟨nw l _ e, r, hr, (div_eq_iff (nw l _ e)).1 eq⟩
  exact D.law T (sheet_local G F Q m) G.u
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti Metric
variable {M N V P : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {π : C(N, M)} {κ : P × ℝ → M} {A B : Set M} {σ : Fin 3 → N → N}
  {𝒜 : (V → M) → V → Prop} {z w : C(N, ℂ)} {v : M → ℂ} {ω : ℂ}
def twins (π : C(N, M)) (B : Set M) (z w : C(N, ℂ)) : Set M :=
  {x | x ∈ B ∧ ∃ y, π y = x ∧ z y = 0 ∧ w y = 0}
lemma Side.plain [CompactSpace P] (S : Side π κ B σ ω 𝒜 z w v) (hπ : IsLocalHomeomorph π)
    (o : Germ.Ori M)
    (W : Wall κ A B) (a : Sheets π (A ∪ Set.range κ))
    (no : twins π B z w = ∅) :
    Chiral.Level.total (Germ.B (raise hπ o)) =
      3 * Chiral.Level.total (Germ.B o) := by
  obtain ⟨h, hh, onto, low, side⟩ := W.height
  have Q := reflect o W.emb hh onto
  obtain ⟨s, cs, es⟩ := a
  have edge {x : M} (hx : h x = 0) : ∃ p, κ (p, 0) = x := by
    obtain ⟨p, t, a, b, rfl⟩ := onto x ⟨show -1 < h x by rw [hx]; norm_num,
      show h x < 1 by rw [hx]; norm_num⟩
    rw [hh p t a b] at hx
    exact ⟨p, hx ▸ rfl⟩
  have nz {y : N} (hy : 0 ≤ h (π y)) (hz : z y = 0) : w y ≠ 0 := by
    rcases side _ hy with b | ⟨p,hp⟩
    · exact fun hw ↦ Set.notMem_empty _ (no ▸ (show π y ∈ twins π B z w from ⟨b,y,rfl,hz,hw⟩))
    · exact (S.wall y p hp hz).1
  have H : Local π h (turnover κ) σ ω 𝒜 z w v := by
    refine ⟨S.soft, S.surj, S.turns, S.root, S.turn_z, S.turn_w,
      fun y hy ↦ or_iff_not_imp_left.2 fun e ↦ nz hy (not_not.1 e), S.quot,
      fun y hy hz ↦ S.reg y (side _ hy) hz (nz hy hz), fun y hy hz ↦ ?_⟩
    obtain ⟨p,hp⟩ := edge hy
    exact (S.wall y p hp hz).2
  exact H.law hπ (s := fun r x ↦ σ r (s x))
    ⟨fun r ↦ (S.turns.cont r).comp_continuousOn (cs.mono low),
      fun r x hx ↦ (S.turns.foot _ _).trans (es _ (low _ hx)),
      fun _ _ _ _ e ↦ S.turns.one _ _ _ e, fun _ hy ↦ S.turns.all _ _ (es _ (low _ hy))⟩ Q
abbrev Quad : Type := EuclideanSpace ℝ (Fin 4)
structure Cell (π : C(N, M)) (𝒜 : (V → M) → V → Prop) (z w : C(N, ℂ)) (c : M) (G : Set M) where
  J : OpenPartialHomeomorph Quad M
  l : Quad → N
  L : (ℂ × ℂ) ≃L[ℝ] Quad
  R : ℝ
  pos : 0 < R
  sub : ball 0 R ⊆ J.source
  zero : J 0 = c
  into : ∀ x ∈ ball 0 R, J x ∈ G
  cont : ContinuousOn l (ball 0 R)
  foot : ∀ x ∈ ball 0 R, π (l x) = J x
  coord : ∀ x ∈ ball 0 R, (z (l x), w (l x)) = L.symm x
  fits : ∀ (g : Quad → Quad) (φ : M → M), ∀ x ∈ ball 0 R, g x ∈ ball 0 R → ContDiffAt ℝ 1 g x →
    (∀ᶠ t in 𝓝 x, φ (J t) = J (g t)) → Fits 𝒜 φ (J x)
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [T2Space P] in
lemma Side.cell (S : Side π κ B σ ω 𝒜 z w v) {y : N} (hy : π y ∈ B)
    (hz : z y = 0) (hw : w y = 0) {G : Set M} (hG : G ∈ 𝓝 (π y)) :
    Nonempty (Cell π 𝒜 z w (π y) G) := by
  obtain ⟨q, u, l, hq, rfl, hl, sm, bij⟩ := S.twin y hy hz hw
  let f : V → ℂ × ℂ := fun t ↦ (z (l t), w (l t))
  let L : (ℂ × ℂ) ≃L[ℝ] Quad := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let D : V ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ f u)
    (LinearMap.ker_eq_bot.2 bij.1) (LinearMap.range_eq_top.2 bij.2)
  have dg : ContDiffAt ℝ 1 (L ∘ f) u := L.contDiff.contDiffAt.comp u sm
  have hD : HasFDerivAt (L ∘ f) ((D.trans L : V ≃L[ℝ] Quad) : V →L[ℝ] Quad) u := by
    have a : HasFDerivAt f (D : V →L[ℝ] ℂ × ℂ) u := by
      have e : (D : V →L[ℝ] ℂ × ℂ) = fderiv ℝ f u := ContinuousLinearMap.ext fun x ↦ rfl
      rw [e]
      exact (sm.differentiableAt one_ne_zero).hasFDerivAt
    exact L.hasFDerivAt.comp u a
  let T := dg.toOpenPartialHomeomorph (L ∘ f) hD one_ne_zero
  have hu : u ∈ T.source := dg.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have Tf : ⇑T = L ∘ f := dg.toOpenPartialHomeomorph_coe hD one_ne_zero
  have T0 : T u = 0 := by
    rw [Tf]
    change L (z (l u), w (l u)) = 0
    rw [hz, hw]
    exact map_zero L
  have h0 : (0 : Quad) ∈ T.target := T0 ▸ T.map_source hu
  have back : T.symm 0 = u := by rw [← T0, T.left_inv hu]
  have dT : ContDiffAt ℝ 1 T.symm 0 := by
    have := dg.to_localInverse hD one_ne_zero
    have e : (L ∘ f) u = 0 := by rw [← Tf, T0]
    rw [e] at this
    exact this
  obtain ⟨e, eu, he⟩ := S.soft.emb hq
  have cT : Filter.Tendsto T.symm (𝓝 0) (𝓝 u) := by
    have := T.symm.continuousAt (x := 0) h0
    rwa [ContinuousAt, back] at this
  have qu : π (l u) = q u := (hl.self_of_nhds).2
  have good : ∀ᶠ x in 𝓝 (0 : Quad), x ∈ T.target ∧ T.symm x ∈ e.source ∧ q (T.symm x) ∈ G ∧
      (ContinuousAt l (T.symm x) ∧ π (l (T.symm x)) = q (T.symm x)) ∧
      ContDiffAt ℝ 1 T.symm x ∧ ContDiffAt ℝ 1 T (T.symm x) := by
    have n₁ : ∀ᶠ t in 𝓝 u, t ∈ e.source := e.open_source.mem_nhds eu
    have n₂ : ∀ᶠ t in 𝓝 u, q t ∈ G := (S.soft.cont hq).eventually_mem (qu ▸ hG)
    have n₃ : ∀ᶠ t in 𝓝 u, ContDiffAt ℝ 1 T t := by
      rw [Tf]
      exact dg.eventually (by simp)
    filter_upwards [T.open_target.mem_nhds h0, cT.eventually n₁, cT.eventually n₂,
      cT.eventually hl, dT.eventually (by simp), cT.eventually n₃] with x a b c d g h
    exact ⟨a, b, c, d, g, h⟩
  obtain ⟨R, pos, hR⟩ := Metric.eventually_nhds_iff_ball.1 good
  refine ⟨⟨T.symm.trans e, l ∘ T.symm, L, R, pos, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun g φ x hx hg dg' ev ↦ ?_⟩⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(hR x hx).1, (hR x hx).2.1⟩
  · change e (T.symm 0) = _
    rw [back, (he u eu).1, qu]
  · obtain ⟨-, a, b, -⟩ := hR x hx
    change e (T.symm x) ∈ G
    rwa [(he _ a).1]
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    exact (d.1.comp h.continuousAt).continuousWithinAt
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    exact d.2.trans (he _ b).1.symm
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    have := T.right_inv a
    rw [Tf] at this
    have := congrArg L.symm this
    rwa [Function.comp_apply, L.symm_apply_apply] at this
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    obtain ⟨a', b', c', d', h', k'⟩ := hR _ hg
    refine ⟨q, T.symm x, q, T.symm (g x), T.symm ∘ g ∘ T, (he _ b).2, (he _ b).1.symm, (he _ b').2,
      ?_, ?_, ?_, ?_⟩
    · rw [ev.self_of_nhds]
      exact (he _ b').1.symm
    · refine ContDiffAt.comp (T.symm x) ?_ (ContDiffAt.comp (T.symm x) ?_ k)
      · rw [Function.comp_apply, T.right_inv a]
        exact h'
      · rwa [T.right_inv a]
    · simp only [Function.comp_apply, T.right_inv a]
    · have tx : Filter.Tendsto T (𝓝 (T.symm x)) (𝓝 x) := by
        have := T.continuousAt (T.map_target a)
        rwa [ContinuousAt, T.right_inv a] at this
      have gx : Filter.Tendsto (g ∘ T) (𝓝 (T.symm x)) (𝓝 (g x)) := dg'.continuousAt.tendsto.comp tx
      have n₁ : ∀ᶠ t in 𝓝 (g x), T.symm t ∈ e.source :=
        h'.continuousAt.eventually_mem (e.open_source.mem_nhds b')
      filter_upwards [T.open_source.mem_nhds (T.map_target a), e.open_source.mem_nhds b,
        tx.eventually ev, gx.eventually n₁] with t t₁ t₂ t₃ t₄
      change q (T.symm (g (T t))) = φ (q t)
      have : φ (e (T.symm (T t))) = e (T.symm (g (T t))) := t₃
      have t₄ : T.symm (g (T t)) ∈ e.source := t₄
      rw [T.left_inv t₁, (he _ t₂).1, (he _ t₄).1] at this
      exact this.symm
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti Metric
section Maps
lemma logistic {a : ℝ} (ha : a ≠ 0) (b : ℝ) : IsOpenEmbedding fun t ↦ a * Real.sigmoid t + b := by
  have h : IsOpenEmbedding Real.sigmoid := by
    have o : (Set.range Real.sigmoid).OrdConnected := by rw [Real.range_sigmoid]; exact Set.ordConnected_Ioo
    exact ⟨Real.sigmoid_strictMono.isEmbedding_of_ordConnected o, by rw [Real.range_sigmoid]; exact isOpen_Ioo⟩
  exact ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).isOpenEmbedding.comp h
abbrev Ball3 : Type := sphere (0 : Quad) 1
def swell (R : ℝ) (q : Ball3 × ℝ) : Quad := (R * Real.sigmoid q.2) • (q.1 : Quad)
lemma swell_open {R : ℝ} (hR : 0 < R) : IsOpenEmbedding (swell R) := by
  let k (t : ℝ) : Set.Ioi (0 : ℝ) := ⟨R * Real.sigmoid t, mul_pos hR (Real.sigmoid_pos t)⟩
  have hk : IsOpenEmbedding k := by
    refine IsOpenEmbedding.of_comp k (isOpen_Ioi.isOpenEmbedding_subtypeVal) ?_
    have := logistic hR.ne' 0
    simp only [add_zero] at this
    exact this
  have o : IsOpenEmbedding (Subtype.val : ({0}ᶜ : Set Quad) → Quad) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  exact (o.comp (homeomorphUnitSphereProd Quad).symm.isOpenEmbedding).comp
    (IsOpenEmbedding.id.prodMap hk)
lemma swell_norm {R : ℝ} (hR : 0 < R) (q : Ball3 × ℝ) : ‖swell R q‖ = R * Real.sigmoid q.2 := by
  rw [swell, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg]
  exact (mul_pos hR (Real.sigmoid_pos _)).le
def bounce (R : ℝ) (x : Quad) : Quad := ((R - ‖x‖) / ‖x‖) • x
lemma bounce_swell {R : ℝ} (hR : 0 < R) (q : Ball3 × ℝ) :
    bounce R (swell R q) = swell R (flop Ball3 q) := by
  have p := Real.sigmoid_pos q.2
  rw [bounce, swell_norm hR, swell, swell, smul_smul]
  congr 1
  change _ = R * Real.sigmoid (-q.2)
  rw [Real.sigmoid_neg]
  field_simp
lemma bounce_smooth (R : ℝ) {x : Quad} (hx : x ≠ 0) : ContDiffAt ℝ 1 (bounce R) x := by
  have n := contDiffAt_norm ℝ (n := 1) hx
  exact ((contDiffAt_const.sub n).div n (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
end Maps
variable {M N V P : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {π : C(N, M)} {κ : P × ℝ → M} {A B : Set M} {σ : Fin 3 → N → N}
  {𝒜 : (V → M) → V → Prop} {z w : C(N, ℂ)} {v : M → ℂ} {ω : ℂ}
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma Sheets.mono {U U' : Set M} (a : Sheets π U) (h : U' ⊆ U) : Sheets π U' := by
  obtain ⟨s, cs, es⟩ := a
  exact ⟨s, cs.mono h, fun x hx ↦ es x (h hx)⟩
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
lemma Sheets.union {U U' : Set M} (a : Sheets π U) (a' : Sheets π U') (hU : IsOpen U)
    (hU' : IsOpen U') (d : Disjoint U U') : Sheets π (U ∪ U') := by
  classical
  obtain ⟨s, cs, es⟩ := a
  obtain ⟨t, ct, et⟩ := a'
  let f (x : M) : N := if x ∈ U then s x else t x
  have l : Set.EqOn f s U := fun _ hx ↦ ite_eq_left hx
  have r : Set.EqOn f t U' := fun _ hx ↦ ite_eq_right fun h ↦ Set.disjoint_left.1 d h hx
  refine ⟨f, (continuousOn_union_iff_of_isOpen hU hU').2 ⟨cs.congr l, ct.congr r⟩, fun x hx ↦ ?_⟩
  rcases hx with k | k
  · rw [l k, es _ k]
  · rw [r k, et _ k]
namespace Cell
variable {c : M} {G : Set M} (C : Cell π 𝒜 z w c G)
def disc : Set M := C.J '' ball 0 C.R
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma disc_open : IsOpen C.disc := C.J.isOpen_image_of_subset_source isOpen_ball C.sub
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma disc_sub : C.disc ⊆ G := by
  rintro _ ⟨x, hx, rfl⟩
  exact C.into x hx
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma inj {x y : Quad} (hx : x ∈ ball 0 C.R) (hy : y ∈ ball 0 C.R) (e : C.J x = C.J y) : x = y :=
  C.J.injOn (C.sub hx) (C.sub hy) e
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma sheets : Sheets π C.disc := by
  refine ⟨C.l ∘ C.J.symm, ?_, fun _ hx ↦ ?_⟩
  · refine C.cont.comp (C.J.symm.continuousOn.mono ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact C.J.map_source (C.sub hx)
    · rintro _ ⟨x, hx, rfl⟩
      rwa [C.J.left_inv (C.sub hx)]
  · obtain ⟨x, hx, rfl⟩ := hx
    rw [Function.comp_apply, C.J.left_inv (C.sub hx), C.foot x hx]
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma above (T : Turns π σ) (hz : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y)
    (hw : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y) {x : Quad} (hx : x ∈ ball 0 C.R) {y : N}
    (hy : π y = C.J x) : ∃ j : ℕ, z y = ω ^ j * (C.L.symm x).1 ∧ w y = ω ^ j * (C.L.symm x).2 := by
  obtain ⟨j, rfl⟩ := T.all (C.l x) y (by rw [C.foot x hx, hy])
  exact ⟨j, by rw [hz, ← C.coord x hx], by rw [hw, ← C.coord x hx]⟩
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma only (T : Turns π σ) (h0 : ω ≠ 0) (hz : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y)
    (hw : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y) {x : Quad} (hx : x ∈ ball 0 C.R) {y : N}
    (hy : π y = C.J x) (a : z y = 0) (b : w y = 0) : x = 0 := by
  obtain ⟨j, h, k⟩ := C.above T hz hw hx hy
  have p := pow_ne_zero j h0
  have : C.L.symm x = 0 := Prod.ext
    ((mul_eq_zero.1 (h.symm.trans a)).resolve_left p) ((mul_eq_zero.1 (k.symm.trans b)).resolve_left p)
  exact (map_eq_zero_iff _ C.L.symm.injective).1 this
def rim (q : Ball3 × ℝ) : M := C.J (swell C.R q)
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma swell_mem (q : Ball3 × ℝ) : swell C.R q ∈ ball 0 C.R := by
  rw [mem_ball_zero_iff, swell_norm C.pos]
  exact mul_lt_of_lt_one_right C.pos (Real.sigmoid_lt_one _)
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma rim_open : IsOpenEmbedding C.rim := by
  let S : Set Quad := ball 0 C.R
  have a : IsOpenEmbedding (S.domRestrict C.J) := by
    refine .of_continuous_injective_isOpenMap ((C.J.continuousOn.mono C.sub).domRestrict) ?_ ?_
    · exact fun x y e ↦ Subtype.ext (C.inj x.2 y.2 e)
    · intro U hU
      have h := (isOpen_ball (x := (0 : Quad)) (ε := C.R)).isOpenMap_subtypeVal U hU
      rw [Set.domRestrict_eq, Set.image_comp]
      exact C.J.isOpen_image_of_subset_source h fun _ ⟨x, _, e⟩ ↦ C.sub (e ▸ x.2)
  have b : IsOpenEmbedding fun q ↦ (⟨swell C.R q, C.swell_mem q⟩ : S) :=
    .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal (swell_open C.pos)
  exact a.comp b
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma rim_mem (q : Ball3 × ℝ) : C.rim q ∈ C.disc := ⟨_, C.swell_mem q, rfl⟩
def core : Set M := C.J '' ball 0 (C.R / 2)
def lump : Set M := C.J '' closedBall 0 (C.R / 2)
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma half_sub : closedBall (0 : Quad) (C.R / 2) ⊆ ball 0 C.R :=
  closedBall_subset_ball (half_lt_self C.pos)
omit [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma lump_closed : IsClosed C.lump :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (C.J.continuousOn.mono (C.half_sub.trans C.sub))).isClosed
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma core_open : IsOpen C.core :=
  C.J.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_closedBall.trans C.half_sub).trans C.sub)
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma lump_sub : C.lump ⊆ C.disc := Set.image_mono C.half_sub
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma core_sub : C.core ⊆ C.lump := Set.image_mono ball_subset_closedBall
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma rim_core {q : Ball3 × ℝ} (h : q.2 < 0) : C.rim q ∈ C.core := by
  refine ⟨_, ?_, rfl⟩
  rw [mem_ball_zero_iff, swell_norm C.pos]
  have := Real.sigmoid_strictMono h
  rw [Real.sigmoid_zero] at this
  have := mul_lt_mul_of_pos_left this C.pos
  linarith
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma rim_lump {q : Ball3 × ℝ} (h : 0 < q.2) : C.rim q ∉ C.lump := by
  rintro ⟨x, hx, e⟩
  have := C.inj (C.half_sub hx) (C.swell_mem q) e
  subst this
  rw [mem_closedBall_zero_iff, swell_norm C.pos] at hx
  have := Real.sigmoid_strictMono h
  rw [Real.sigmoid_zero] at this
  have := mul_lt_mul_of_pos_left this C.pos
  linarith
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V] in
lemma rim_zero {x : M} (h : x ∈ C.lump) (k : x ∉ C.core) : ∃ p, C.rim (p, 0) = x := by
  obtain ⟨y, hy, rfl⟩ := h
  have e : ‖y‖ = C.R / 2 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hy) (not_lt.1 fun c ↦ k ⟨y, ?_, rfl⟩)
    exact mem_ball_zero_iff.2 c
  have p := half_pos C.pos
  refine ⟨⟨(C.R / 2)⁻¹ • y, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, e, norm_inv, Real.norm_of_nonneg p.le,
      inv_mul_cancel₀ p.ne']
  · rw [rim, swell]
    congr 1
    simp only [Real.sigmoid_zero, smul_smul]
    rw [← div_eq_mul_inv C.R 2, mul_inv_cancel₀ p.ne', one_smul]
end Cell
end Chiral.Carrier
namespace Chiral.Carrier
open Module TopologicalSpace Topology TauCeti Metric
variable {M N V P : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {π : C(N, M)} {κ : P × ℝ → M} {A B : Set M} {σ : Fin 3 → N → N}
  {𝒜 : (V → M) → V → Prop} {z w : C(N, ℂ)} {v : M → ℂ} {ω : ℂ}
omit [T2Space M] [CompactSpace M] [T2Space N] [T2Space P] in
lemma Side.finite (S : Side π κ B σ ω 𝒜 z w v) (W : Wall κ A B) : (twins π B z w).Finite := by
  have h0 : ω ≠ 0 := S.root.ne_zero (by norm_num)
  have e : twins π B z w = Aᶜ ∩ π '' ({y | z y = 0} ∩ {y | w y = 0}) := by
    ext x
    constructor
    · rintro ⟨hB, y, rfl, hz, hw⟩
      exact ⟨fun h ↦ Set.disjoint_left.1 W.apart h hB, y, ⟨hz, hw⟩, rfl⟩
    · rintro ⟨hA, y, ⟨hz, hw⟩, rfl⟩
      refine ⟨?_, y, rfl, hz, hw⟩
      rcases W.all (π y) with h | h | ⟨p, h⟩
      · exact absurd h hA
      · exact h
      · exact absurd hw (S.wall y p h hz).1
  have cpt : IsCompact (twins π B z w) := by
    rw [e]
    refine IsCompact.inter_left (IsCompact.image ?_ π.continuous) W.openA.isClosed_compl
    exact ((isClosed_eq z.continuous continuous_const).inter
      (isClosed_eq w.continuous continuous_const)).isCompact
  have loc (x : M) (hx : x ∈ twins π B z w) : ∃ U ∈ 𝓝 x, U ∩ twins π B z w ⊆ {x} := by
    obtain ⟨hB, y, rfl, hz, hw⟩ := hx
    obtain ⟨C⟩ := S.cell hB hz hw Filter.univ_mem
    refine ⟨C.disc, C.disc_open.mem_nhds ⟨0, mem_ball_self C.pos, C.zero⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, -, y', hy', hz', hw'⟩
    rw [C.only S.turns h0 S.turn_z S.turn_w ht hy' hz' hw']
    exact C.zero
  choose! U hU sub using loc
  obtain ⟨t, ht, cov⟩ := cpt.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨a, ha, xa⟩ := Set.mem_iUnion₂.1 (cov hx)
  have : x = a := sub a (ht a ha) ⟨xa, hx⟩
  exact this ▸ ha
def squash (κ : P × ℝ → M) (δ : ℝ) (q : P × ℝ) : M := κ (q.1, 2 * δ * Real.sigmoid q.2 + -δ)
omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace P] [T2Space P] in
lemma squash_zero (κ : P × ℝ → M) (δ : ℝ) (p : P) : squash κ δ (p, 0) = κ (p, 0) := by
  rw [squash, Real.sigmoid_zero]
  congr 2
  ring
omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [T2Space P] in
lemma squash_flop (κ : P × ℝ → M) (δ : ℝ) (q : P × ℝ) :
    squash κ δ (flop P q) = κ (flop P (q.1, 2 * δ * Real.sigmoid q.2 + -δ)) := by
  refine congrArg κ (Prod.ext rfl ?_)
  change 2 * δ * Real.sigmoid (-q.2) + -δ = -(2 * δ * Real.sigmoid q.2 + -δ)
  rw [Real.sigmoid_neg]
  ring
omit [T2Space M] [CompactSpace M] [T2Space P] in
lemma squash_open {κ : P × ℝ → M} (h : IsOpenEmbedding κ) {δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (squash κ δ) :=
  h.comp (IsOpenEmbedding.id.prodMap (logistic (by positivity) (-δ)))
lemma wave_lt {δ t : ℝ} (hδ : 0 < δ) (ht : t < 0) : 2 * δ * Real.sigmoid t + -δ < 0 := by
  have := Real.sigmoid_strictMono ht
  rw [Real.sigmoid_zero] at this
  nlinarith
lemma wave_gt {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 < 2 * δ * Real.sigmoid t + -δ := by
  have := Real.sigmoid_strictMono ht
  rw [Real.sigmoid_zero] at this
  nlinarith
lemma wave_mem {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 2 * δ * Real.sigmoid t + -δ ∈ Set.Icc (-δ) δ := by
  have a := Real.sigmoid_pos t
  have b := Real.sigmoid_lt_one t
  constructor <;> nlinarith
def pairCollar {P Q : Type} (κ : P × ℝ → M) (μ : Q × ℝ → M) (q : (P ⊕ Q) × ℝ) : M :=
  Sum.elim (fun p ↦ κ (p, q.2)) (fun p ↦ μ (p, q.2)) q.1
omit [T2Space M] [CompactSpace M] in
lemma pairCollar_open {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {κ : P × ℝ → M}
    {μ : Q × ℝ → M} (hκ : IsOpenEmbedding κ) (hμ : IsOpenEmbedding μ)
    (d : Disjoint (Set.range κ) (Set.range μ)) : IsOpenEmbedding (pairCollar κ μ) := by
  have i : Function.Injective (Sum.elim κ μ) :=
    hκ.injective.sumElim hμ.injective fun a b e ↦
      Set.disjoint_left.1 d ⟨a, rfl⟩ (e ▸ ⟨b, rfl⟩)
  have := (hκ.sumElim hμ i).comp (Homeomorph.sumProdDistrib (X := P) (Y := Q) (Z := ℝ)).isOpenEmbedding
  convert this using 1
  ext ⟨p | p, t⟩ <;> rfl
omit [CompactSpace M] [T2Space N] [CompactSpace N] [T2Space P] in
lemma Side.step [CompactSpace P] (S : Side π κ B σ ω 𝒜 z w v) (W : Wall κ A B)
    (a : Sheets π (A ∪ Set.range κ)) {y : N} (hy : π y ∈ B) (hz : z y = 0) (hw : w y = 0) :
    ∃ (κ' : (P ⊕ Ball3) × ℝ → M) (A' B' : Set M), Wall κ' A' B' ∧
      Sheets π (A' ∪ Set.range κ') ∧ Side π κ' B' σ ω 𝒜 z w v ∧
      twins π B' z w ⊂ twins π B z w := by
  have h0 : ω ≠ 0 := S.root.ne_zero (by norm_num)
  obtain ⟨δ, hδ, far⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p, ∀ t ∈ Set.Icc (-δ) δ, κ (p, t) ≠ π y := by
    by_cases k : ∃ q, κ q = π y
    · obtain ⟨⟨p₀, t₀⟩, h₀⟩ := k
      have t0 : t₀ ≠ 0 := by
        rintro rfl
        exact (S.wall y p₀ h₀ hz).1 hw
      have := abs_pos.2 t0
      refine ⟨|t₀| / 2, by positivity, fun p t ht e ↦ ?_⟩
      have e := (Prod.ext_iff.1 (W.emb.injective (e.trans h₀.symm))).2
      have := abs_le.2 ht
      rw [show t = t₀ from e] at this
      linarith
    · exact ⟨1, one_pos, fun p t _ e ↦ k ⟨_, e⟩⟩
  let K : Set M := κ '' (Set.univ ×ˢ Set.Icc (-δ) δ)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image W.emb.continuous).isClosed
  have hG : B ∩ Kᶜ ∈ 𝓝 (π y) := (W.openB.inter hK.isOpen_compl).mem_nhds ⟨hy, by
    rintro ⟨⟨p, t⟩, ⟨-, ht⟩, e⟩
    exact far p t ht e⟩
  obtain ⟨C⟩ := S.cell hy hz hw hG
  let κ₀ := squash κ δ
  have o₀ : IsOpenEmbedding κ₀ := squash_open W.emb hδ
  have in₀ (q) : κ₀ q ∈ K := ⟨_, ⟨trivial, wave_mem hδ q.2⟩, rfl⟩
  have apart : Disjoint (Set.range κ₀) C.disc := Set.disjoint_left.2 fun x ⟨q, e⟩ h ↦
    (C.disc_sub h).2 (e ▸ in₀ q)
  let κ' : (P ⊕ Ball3) × ℝ → M := pairCollar κ₀ C.rim
  have o' : IsOpenEmbedding κ' := pairCollar_open o₀ C.rim_open
    (apart.mono_right fun x ⟨q, e⟩ ↦ e ▸ C.rim_mem q)
  have flat (q) : turnover κ' (κ₀ q) = turnover κ (κ₀ q) := by
    refine (turnover_apply o'.injective (Sum.inl q.1, q.2)).trans ?_
    exact (squash_flop κ δ q).trans (turnover_apply W.emb.injective _).symm
  have round (q) : turnover κ' (C.rim q) = C.J (bounce C.R (swell C.R q)) := by
    rw [bounce_swell C.pos]
    exact turnover_apply o'.injective (Sum.inr q.1, q.2)
  have lumpB : C.disc ⊆ B := C.disc_sub.trans Set.inter_subset_left
  have mid (s) : ‖swell C.R (s, 0)‖ = C.R / 2 := by
    rw [swell_norm C.pos, Real.sigmoid_zero]
    rfl
  refine ⟨κ', A ∪ C.core, B ∩ C.lumpᶜ, ?_, ?_, ?_, ?_⟩
  · refine ⟨o', W.openA.union C.core_open, W.openB.inter C.lump_closed.isOpen_compl, ?_, fun x ↦ ?_,
      fun p t ht ↦ ?_, fun p t ht ↦ ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro x (h | h) ⟨h₁, h₂⟩
      · exact Set.disjoint_left.1 W.apart h h₁
      · exact h₂ (C.core_sub h)
    · rcases W.all x with h | h | ⟨p, h⟩
      · exact Or.inl (Or.inl h)
      · by_cases l : x ∈ C.lump
        · by_cases k : x ∈ C.core
          · exact Or.inl (Or.inr k)
          · obtain ⟨p, e⟩ := C.rim_zero l k
            exact Or.inr (Or.inr ⟨Sum.inr p, e⟩)
        · exact Or.inr (Or.inl ⟨h, l⟩)
      · exact Or.inr (Or.inr ⟨Sum.inl p, (squash_zero κ δ p).trans h⟩)
    · rcases p with p | p
      · exact Or.inl (W.neg p _ (wave_lt hδ ht))
      · exact Or.inr (C.rim_core ht)
    · rcases p with p | p
      · exact ⟨W.pos p _ (wave_gt hδ ht), fun h ↦
          Set.disjoint_left.1 apart ⟨(p, t), rfl⟩ (C.lump_sub h)⟩
      · exact ⟨lumpB (C.rim_mem _), C.rim_lump ht⟩
  · have a₁ : Sheets π (A ∪ Set.range κ₀) := a.mono (Set.union_subset_union_right _ (by
      rintro _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩))
    refine (a₁.union C.sheets (W.openA.union o₀.isOpen_range) C.disc_open ?_).mono ?_
    · refine Set.disjoint_union_left.2 ⟨Set.disjoint_left.2 fun x h k ↦ ?_, apart⟩
      exact Set.disjoint_left.1 W.apart h (lumpB k)
    · rintro x ((h | h) | ⟨⟨p | p, t⟩, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (C.lump_sub (C.core_sub h))
      · exact Or.inl (Or.inr ⟨(p, t), h⟩)
      · exact Or.inr (h ▸ C.rim_mem (p, t))
  · refine ⟨S.soft, S.surj, S.turns, S.root, S.turn_z, S.turn_w, S.quot, fun x hx ↦ S.reg x ?_,
      fun x p hp z0 ↦ ?_, fun x hx ↦ S.twin x hx.1⟩
    · rcases hx with h | ⟨p | p, h⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨p, (squash_zero κ δ p).symm.trans h⟩
      · exact Or.inl (lumpB (h ▸ C.rim_mem (p, 0)))
    · rcases p with p | p
      · have hp : κ₀ (p, 0) = π x := hp
        obtain ⟨h₁, h₂⟩ := S.wall x p ((squash_zero κ δ p).symm.trans hp) z0
        have same : ∀ᶠ t in 𝓝 (π x), turnover κ t = turnover κ' t := by
          filter_upwards [o₀.isOpen_range.mem_nhds ⟨_, hp⟩] with t ⟨q, e⟩
          rw [← e, flat]
        refine ⟨h₁, ?_⟩
        filter_upwards [h₂, eventually_eventually_nhds.2 same] with t ⟨h₃, h₄⟩ h₅
        exact ⟨h₃.congr S.soft h₅, by rw [← h₅.self_of_nhds, h₄]⟩
      · have hp : C.rim (p, 0) = π x := hp
        refine ⟨fun w0 ↦ ?_, ?_⟩
        · have := C.only S.turns h0 S.turn_z S.turn_w (C.swell_mem (p, 0)) hp.symm z0 w0
          have n := mid p
          rw [this, norm_zero] at n
          linarith [C.pos]
        · filter_upwards [C.rim_open.isOpen_range.mem_nhds ⟨_, hp⟩] with t ⟨q, e⟩
          subst e
          have nz : swell C.R q ≠ 0 := by
            rw [← norm_pos_iff, swell_norm C.pos]
            exact mul_pos C.pos (Real.sigmoid_pos _)
          have mem : bounce C.R (swell C.R q) ∈ ball 0 C.R := by
            rw [bounce_swell C.pos]
            exact C.swell_mem _
          refine ⟨C.fits (bounce C.R) (turnover κ') _ (C.swell_mem q) mem (bounce_smooth _ nz) ?_, ?_⟩
          · filter_upwards [(swell_open C.pos).isOpen_range.mem_nhds ⟨q, rfl⟩] with t ⟨q', e⟩
            subst e
            exact round q'
          · rw [round]
            have val {t : Quad} (ht : t ∈ ball 0 C.R) :
                v (C.J t) = (C.L.symm t).1 / (C.L.symm t).2 := by
              rw [← C.foot t ht, S.quot, ← C.coord t ht]
            change _ = v (C.J (swell C.R q))
            rw [val mem, val (C.swell_mem q), bounce, map_smul]
            have r : (C.R - ‖swell C.R q‖) / ‖swell C.R q‖ ≠ 0 := by
              refine div_ne_zero (sub_ne_zero.2 ?_) (norm_ne_zero_iff.2 nz)
              exact (mem_ball_zero_iff.1 (C.swell_mem q)).ne'
            rw [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.real_smul,
              mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 r)]
  · refine ⟨fun x ⟨h₁, h₂⟩ ↦ ⟨h₁.1, h₂⟩, fun h ↦ ?_⟩
    have := (h ⟨hy, y, rfl, hz, hw⟩).1.2
    exact this (C.core_sub ⟨0, mem_ball_self (half_pos C.pos), C.zero⟩)

-- Each step enlarges the region with three separate sheets and strictly
-- decreases the finite set of common zeros on the other side of the wall.
lemma Side.law [CompactSpace P]
    (S : Side π κ B σ ω 𝒜 z w v) (hπ : IsLocalHomeomorph π)
    (o : Germ.Ori M)
    (W : Wall κ A B) (a : Sheets π (A ∪ Set.range κ)) :
    Chiral.Level.total (Germ.B (raise hπ o)) =
      3 * Chiral.Level.total (Germ.B o) := by
  have fin := S.finite W
  induction h : (twins π B z w).ncard using Nat.strong_induction_on generalizing P κ A B with
  | _ k ih =>
    subst h
    rcases (twins π B z w).eq_empty_or_nonempty with no | ⟨x, hB, y, rfl, hz, hw⟩
    · exact S.plain hπ o W a no
    · obtain ⟨κ', A', B', W', a', S', lt⟩ := S.step W a hB hz hw
      exact ih _ (Set.ncard_lt_ncard lt fin) S' W' a' (fin.subset lt.subset) rfl
end Chiral.Carrier
noncomputable section
namespace Germ
open Set Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Openness is known on a collar. Propagate it to limit points in the
-- locally injective region by comparing point classes in small disks.
def openLocus (f : X → Y) : Set X :=
  {p | ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ A, IsOpen A → A ⊆ U → IsOpen (f '' A)}

lemma openLocus_open (f : X → Y) : IsOpen (openLocus f) :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨U,o,j,k⟩ => ⟨U,fun _ i => ⟨U,o,i,k⟩,o,j⟩

lemma openLocus_comp {g : Z → X} (i : IsOpenEmbedding g) (f : X → Y) :
    openLocus (f ∘ g) = g ⁻¹' openLocus f := by
  ext p
  constructor
  · rintro ⟨U,o,j,k⟩
    refine ⟨g '' U,i.isOpenMap _ o,mem_image_of_mem _ j,fun A a s => ?_⟩
    have e := k _ (a.preimage i.continuous)
      ((preimage_mono s).trans (preimage_image_eq _ i.injective).le)
    rwa [image_comp,image_preimage_eq_of_subset (s.trans (image_subset_range ..))] at e
  · rintro ⟨U,o,j,k⟩
    refine ⟨g ⁻¹' U,o.preimage i.continuous,j,fun A a s => ?_⟩
    rw [image_comp]
    exact k _ (i.isOpenMap _ a) (image_subset_iff.mpr s)

variable [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  {f : C(X,Y)} {U V : Set X} {p : X}

omit [T2Space X] [LocallyCompactSpace X] in
lemma spot_to_target (i : IsEmbedding f) (j : p ∈ openLocus f) {x : Co X} (k : Spot p x) :
    ∃ y, Spot (f p) y ∧ back f y - x ∈ off foot univ := by
  obtain ⟨U,o,m,r⟩ := j
  let q : U := ⟨p,m⟩
  have l : IsOpenEmbedding (inc (U := U)) := o.isOpenEmbedding_subtypeVal
  have a : IsOpenEmbedding (f.comp (inc (U := U))) :=
    ⟨i.comp l.isEmbedding,by
      change IsOpen (range (U.domRestrict f))
      rw [range_domRestrict]
      exact r _ o Subset.rfl⟩
  obtain ⟨y,h,e⟩ := spot_lift a (Spot.back (p := q) l k)
  have t : Same p (back f y) x := (Same.back_iff (p := q) l.isLocalHomeomorph).mp
    (off_le _ (subset_univ _) e)
  exact ⟨y,h,t.null (fun _ d => i.injective (h.bound (back_sub _ _ d))) k.bound⟩

omit [T2Space X] [LocallyCompactSpace X] in
lemma image_disk (i : IsEmbedding f) (b : ∀ p : Y, AtFour p)
    (o : Ori X) (m : p ∈ closure (openLocus f)) : ∃ V, IsOpen V ∧ f p ∈ V ∧ V ⊆ range f := by
  obtain ⟨U,u,j,_,t⟩ := o.localize p
  obtain ⟨w,c,h⟩ := t.clean
  obtain ⟨A,a,rfl⟩ := i.isInducing.isOpen_iff.mp u
  obtain ⟨V,v,l,s,disk⟩ := (b _).disk a j
  refine ⟨V,v,l,?_⟩
  obtain ⟨q,n,r⟩ := (mem_closure_iff.mp m) (f ⁻¹' V) (v.preimage f.continuous) l
  obtain ⟨x,t,nz⟩ := o.live q
  obtain ⟨y,k,e⟩ := spot_to_target i r t
  intro z hz
  by_contra fz
  obtain ⟨g,bg,d⟩ := disk _ hz
  obtain ⟨α,a,e₁,s₁⟩ := d y k.closed (k.bound.trans (singleton_subset_iff.mpr n))
  have z₀ : w (back f g) = 0 := by
    apply c
    rw [← supp_null]
    exact eq_empty_of_forall_notMem fun a ha => fz ⟨a,bg.bound (back_sub _ _ ha)⟩
  have y₀ := h.stokes (back f a) ((back_sub _ _).trans (preimage_mono (s₁.trans s)))
  rw [d_pull,← e₁,map_sub,map_smul,map_sub,map_smul,z₀,smul_zero,sub_zero] at y₀
  have z₁ := c _ e
  rw [map_sub,sub_eq_zero,h.point q (s n) _ t] at z₁
  exact nz (z₁.symm.trans y₀)

omit [T2Space X] [LocallyCompactSpace X] in
lemma openLocus_limit (i : IsEmbedding f) (b : ∀ p : Y, AtFour p)
    (o : Ori X) (m : p ∈ closure (openLocus f)) : p ∈ openLocus f := by
  obtain ⟨V,v,j,t⟩ := image_disk i b o m
  refine ⟨f ⁻¹' V,v.preimage f.continuous,j,fun A a s => ?_⟩
  obtain ⟨W,h,rfl⟩ := i.isInducing.isOpen_iff.mp a
  rw [image_preimage_eq_inter_range]
  have z : W ∩ range f ⊆ V := by
    rw [← image_preimage_eq_inter_range]
    exact image_subset_iff.mpr s
  rw [show W ∩ range f = W ∩ V from subset_antisymm (subset_inter inter_subset_left z)
    (inter_subset_inter_right _ t)]
  exact h.inter v

lemma openLocus_local {g : X → Y} (o : Ori X) (b : ∀ p : Y, AtFour p)
    (u : IsOpen U) (m : p ∈ U) (c : ContinuousOn g U) (j : InjOn g U)
    (l : p ∈ closure (openLocus g)) : p ∈ openLocus g := by
  obtain ⟨K,k,t,s⟩ := exists_compact_subset u m
  have := isCompact_iff_compactSpace.mp k
  have a := isOpen_interior (s := K)
  have i : IsOpenEmbedding (inc (U := interior K)) := a.isOpenEmbedding_subtypeVal
  have z : IsEmbedding (K.domRestrict g) :=
    ((c.mono s).domRestrict.isClosedEmbedding (fun x y e => Subtype.ext (j (s x.2) (s y.2) e))).isEmbedding
  let f : C(interior K,Y) := ⟨(interior K).domRestrict g,(c.mono (interior_subset.trans s)).domRestrict⟩
  have h : IsEmbedding f := z.comp (IsEmbedding.inclusion interior_subset)
  have e : openLocus f = inc ⁻¹' openLocus g := openLocus_comp i _
  have r : (⟨p,t⟩ : interior K) ∈ closure (openLocus f) := by
    rw [e,← i.isOpenMap.preimage_closure_eq_closure_preimage i.continuous]
    exact l
  have y := openLocus_limit h b (o.comap i) r
  rw [e] at y
  exact y

omit [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y] in
lemma image_open {g : X → Y} (u : IsOpen U) (m : U ⊆ openLocus g) : IsOpen (g '' U) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨p,j,rfl⟩
  obtain ⟨V,v,r,h⟩ := m j
  exact ⟨_,image_mono inter_subset_left,h _ (u.inter v) inter_subset_right,mem_image_of_mem _ ⟨j,r⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
omit [T2Space X] [LocallyCompactSpace X] [LocallyCompactSpace Y] in
lemma orient_plane (o : Ori Y) (q : Y) (d : Module.finrank ℝ E = 4) :
    Nonempty (Ori E) := by
  obtain ⟨V,v,_,_,⟨e⟩⟩ := o.chart q _ isOpen_univ (mem_univ _)
  let a := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E) (F := Ball)
    (by simp [Ball,CapHomology.SphereCuts.R,d])
  exact ⟨o.comap (v.isOpenEmbedding_subtypeVal.comp (a.toHomeomorph.trans e.symm).isOpenEmbedding)⟩

end Germ
end
