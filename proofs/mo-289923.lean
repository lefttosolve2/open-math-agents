import OMAStatements.S_mo_289923
import Mathlib

/-!
# Counterexample for mo-289923

The restriction of an irreducible smooth representation to a closed normal subgroup with
profinite quotient need not be completely reducible.

* `K = ℕ → ZMod 2` (the Cantor group), `HT` = cylinder functions `K → ZMod 2` with the
  discrete topology, `G = HT ⋊ K` (translation action), `Hs = HT`.
* `V` = cylinder functions `K → ℂ`; `(h, k) • f = fun x => (-1) ^ h x * f (x + k)`.
* `V` is irreducible: multiplication operators produce cylinder indicators, translations
  move them around, and they span `V`.
* The `HT`-invariant subspace `{f | f 0 = 0}` has no `HT`-invariant complement.
-/

namespace OMA.P_mo_289923

open Filter Topology

abbrev K := ℕ → ZMod 2

/-- A function on the Cantor group depending only on finitely many coordinates. -/
def IsCyl {α : Type} (f : K → α) : Prop :=
  ∃ n : ℕ, ∀ x y : K, (∀ i < n, x i = y i) → f x = f y

lemma cyl_mono {α : Type} {f : K → α} {n m : ℕ}
    (hn : ∀ x y : K, (∀ i < n, x i = y i) → f x = f y) (h : n ≤ m) :
    ∀ x y : K, (∀ i < m, x i = y i) → f x = f y :=
  fun x y hxy => hn x y (fun i hi => hxy i (lt_of_lt_of_le hi h))

lemma IsCyl.map₂ {α β γ : Type} {f : K → α} {g : K → β} (F : α → β → γ)
    (hf : IsCyl f) (hg : IsCyl g) : IsCyl (fun x => F (f x) (g x)) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, fun x y h => ?_⟩
  show F (f x) (g x) = F (f y) (g y)
  rw [cyl_mono hn (le_max_left n m) x y h, cyl_mono hm (le_max_right n m) x y h]

lemma IsCyl.map {α β : Type} {f : K → α} (F : α → β) (hf : IsCyl f) :
    IsCyl (fun x => F (f x)) := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun x y h => by show F (f x) = F (f y); rw [hn x y h]⟩

lemma isCyl_const {α : Type} (c : α) : IsCyl (fun _ : K => c) := ⟨0, fun _ _ _ => rfl⟩

lemma IsCyl.tr {α : Type} {f : K → α} (k : K) (hf : IsCyl f) : IsCyl (fun x => f (x + k)) := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun x y h => hn _ _ (fun i hi => by simp [h i hi])⟩

lemma isCyl_coord (m : ℕ) : IsCyl (fun x : K => x m) :=
  ⟨m + 1, fun _ _ h => h m (Nat.lt_succ_self m)⟩

/-- The discrete group of cylinder functions `K → ZMod 2`. -/
def HT := {h : K → ZMod 2 // IsCyl h}

instance : TopologicalSpace HT := ⊥
instance : DiscreteTopology HT := ⟨rfl⟩

def mkH (h : K → ZMod 2) (hh : IsCyl h) : HT := (⟨h, hh⟩ : {h : K → ZMod 2 // IsCyl h})
def hv (a : HT) : K → ZMod 2 := Subtype.val (p := fun h => IsCyl h) a
lemma hv_cyl (a : HT) : IsCyl (hv a) := Subtype.property (p := fun h => IsCyl h) a
@[simp] lemma hv_mkH (h : K → ZMod 2) (hh : IsCyl h) : hv (mkH h hh) = h := rfl
lemma HT_ext {a b : HT} (h : hv a = hv b) : a = b := Subtype.ext h

/-- `G = HT ⋊ K` as a type, with the product topology. -/
def G := HT × K

instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace (HT × K))
instance : T2Space G := inferInstanceAs (T2Space (HT × K))
instance : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace (HT × K))
instance : TotallyDisconnectedSpace G := inferInstanceAs (TotallyDisconnectedSpace (HT × K))

def mkG (a : HT) (k : K) : G := (a, k)
def gh (g : G) : HT := Prod.fst (α := HT) (β := K) g
def gk (g : G) : K := Prod.snd (α := HT) (β := K) g
@[simp] lemma gh_mkG (a : HT) (k : K) : gh (mkG a k) = a := rfl
@[simp] lemma gk_mkG (a : HT) (k : K) : gk (mkG a k) = k := rfl
lemma G_ext {a b : G} (h1 : hv (gh a) = hv (gh b)) (h2 : gk a = gk b) : a = b :=
  Prod.ext (HT_ext h1) h2

lemma continuous_gh : Continuous gh := continuous_fst (X := HT) (Y := K)
lemma continuous_gk : Continuous gk := continuous_snd (X := HT) (Y := K)
lemma continuous_mkG : Continuous (fun p : HT × K => mkG p.1 p.2) := continuous_id

instance : Mul G := ⟨fun a b => mkG
  (mkH (fun x => hv (gh a) x + hv (gh b) (x + gk a))
    ((hv_cyl (gh a)).map₂ (· + ·) ((hv_cyl (gh b)).tr (gk a))))
  (gk a + gk b)⟩
instance : One G := ⟨mkG (mkH (fun _ => 0) (isCyl_const 0)) 0⟩
instance : Inv G := ⟨fun a => mkG
  (mkH (fun x => - hv (gh a) (x + - gk a)) (((hv_cyl (gh a)).tr (- gk a)).map (fun t => -t)))
  (- gk a)⟩

@[simp] lemma hv_mul (a b : G) (x : K) :
    hv (gh (a * b)) x = hv (gh a) x + hv (gh b) (x + gk a) := rfl
@[simp] lemma gk_mul (a b : G) : gk (a * b) = gk a + gk b := rfl
@[simp] lemma hv_one (x : K) : hv (gh (1 : G)) x = 0 := rfl
@[simp] lemma gk_one : gk (1 : G) = 0 := rfl
@[simp] lemma hv_inv (a : G) (x : K) : hv (gh a⁻¹) x = - hv (gh a) (x + - gk a) := rfl
@[simp] lemma gk_inv (a : G) : gk a⁻¹ = - gk a := rfl

instance : Group G := Group.ofLeftAxioms
  (fun a b c => G_ext (funext fun x => by simp [add_assoc]) (by simp [add_assoc]))
  (fun a => G_ext (funext fun x => by simp) (by simp))
  (fun a => G_ext (funext fun x => by rw [hv_mul, hv_inv, gk_inv, hv_one]; exact neg_add_cancel _)
    (by simp))

lemma eventually_eq_discrete {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f : X → Y} (hf : Continuous f) (p : X) :
    ∀ᶠ q in 𝓝 p, f q = f p := by
  have := hf.tendsto p
  rw [nhds_discrete Y, tendsto_pure] at this
  exact this

lemma continuous_of_eventually {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f : X → Y} (h : ∀ p, ∀ᶠ q in 𝓝 p, f q = f p) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [ContinuousAt, nhds_discrete Y, tendsto_pure]
  exact h p

lemma eventually_coords {X : Type} [TopologicalSpace X] {f : X → K} (hf : Continuous f)
    (p : X) (n : ℕ) : ∀ᶠ q in 𝓝 p, ∀ i < n, f q i = f p i := by
  have : ∀ᶠ q in 𝓝 p, ∀ i ∈ Finset.range n, f q i = f p i := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact eventually_eq_discrete ((continuous_apply i).comp hf) p
  filter_upwards [this] with q hq i hi
  exact hq i (Finset.mem_range.2 hi)

lemma continuous_G_of {X : Type} [TopologicalSpace X] {F : X → G}
    (h1 : Continuous (fun x => gh (F x))) (h2 : Continuous (fun x => gk (F x))) :
    Continuous F :=
  continuous_mkG.comp (h1.prodMk h2)

instance : IsTopologicalGroup G where
  continuous_mul := by
    refine continuous_G_of ?_ (continuous_add.comp
      ((continuous_gk.comp continuous_fst).prodMk (continuous_gk.comp continuous_snd)))
    refine continuous_of_eventually fun p => ?_
    obtain ⟨n, hn⟩ := hv_cyl (gh p.2)
    filter_upwards [eventually_eq_discrete (continuous_gh.comp continuous_fst) p,
      eventually_eq_discrete (continuous_gh.comp continuous_snd) p,
      eventually_coords (continuous_gk.comp continuous_fst) p n] with q h1 h2 h3
    apply HT_ext
    funext x
    simp only [Function.comp_apply] at h1 h2 h3
    show hv (gh (q.1 * q.2)) x = hv (gh (p.1 * p.2)) x
    rw [hv_mul, hv_mul, h1, h2]
    congr 1
    exact hn _ _ (fun i hi => by simp [h3 i hi])
  continuous_inv := by
    refine continuous_G_of ?_ (continuous_gk.neg)
    refine continuous_of_eventually fun p => ?_
    obtain ⟨n, hn⟩ := hv_cyl (gh p)
    filter_upwards [eventually_eq_discrete continuous_gh p,
      eventually_coords continuous_gk p n] with q h1 h3
    apply HT_ext
    funext x
    show hv (gh q⁻¹) x = hv (gh p⁻¹) x
    rw [hv_inv, hv_inv, h1]
    congr 1
    exact hn _ _ (fun i hi => by simp [h3 i hi])

/-- The closed normal subgroup `HT`. -/
def Hs : Subgroup G where
  carrier := {g | gk g = 0}
  mul_mem' := by intro a b ha hb; simp_all
  one_mem' := by simp
  inv_mem' := by intro a ha; simp_all

instance Hs_normal : Hs.Normal := ⟨fun n hn g => by
  show gk (g * n * g⁻¹) = 0
  have : gk n = 0 := hn
  simp [this]⟩

lemma Hs_closed : IsClosed (Hs : Set G) :=
  isClosed_singleton.preimage continuous_gk

def r : G ⧸ Hs → K := Quotient.lift (s := QuotientGroup.leftRel Hs) gk (by
  intro a b h
  have h' : a⁻¹ * b ∈ Hs := QuotientGroup.leftRel_apply.1 h
  have : gk (a⁻¹ * b) = 0 := h'
  simp at this
  rw [neg_add_eq_zero] at this
  exact this)

lemma r_mk (g : G) : r (QuotientGroup.mk g) = gk g := rfl

lemma continuous_r : Continuous r := continuous_gk.quotient_lift _

lemma r_injective : Function.Injective r := by
  intro a b h
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  rw [r_mk, r_mk] at h
  rw [QuotientGroup.eq]
  show gk (a⁻¹ * b) = 0
  simp [h]

def s0 (k : K) : G ⧸ Hs := QuotientGroup.mk (mkG (mkH (fun _ => 0) (isCyl_const 0)) k)

lemma s0_surjective : Function.Surjective s0 := by
  intro q
  induction q using QuotientGroup.induction_on with | H g => ?_
  refine ⟨gk g, ?_⟩
  rw [s0, QuotientGroup.eq]
  show gk (_ * g) = 0
  simp

lemma continuous_s0 : Continuous s0 :=
  QuotientGroup.continuous_mk.comp (continuous_mkG.comp (continuous_const.prodMk continuous_id))

lemma quot_compact : CompactSpace (G ⧸ Hs) :=
  ⟨by rw [← s0_surjective.range_eq]; exact isCompact_range continuous_s0⟩

lemma quot_t2 : T2Space (G ⧸ Hs) := T2Space.of_injective_continuous r_injective continuous_r

lemma quot_td : TotallyDisconnectedSpace (G ⧸ Hs) := by
  constructor
  intro s _ hs
  have := (hs.image r continuous_r.continuousOn).subsingleton
  exact (this.preimage r_injective).anti (Set.subset_preimage_image r s)

/-! The representation. -/

def sgn (a : ZMod 2) : ℂ := (-1 : ℂ) ^ a.val

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rw [sgn, sgn, sgn, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

def Vs : Submodule ℂ (K → ℂ) where
  carrier := {f | IsCyl f}
  add_mem' := fun ha hb => ha.map₂ (· + ·) hb
  zero_mem' := isCyl_const (0 : ℂ)
  smul_mem' := fun c _ hf => hf.map (c * ·)

abbrev V := ↥Vs

def actF (g : G) (f : K → ℂ) : K → ℂ := fun x => sgn (hv (gh g) x) * f (x + gk g)

lemma actF_cyl (g : G) {f : K → ℂ} (hf : IsCyl f) : IsCyl (actF g f) :=
  ((hv_cyl (gh g)).map sgn).map₂ (· * ·) (hf.tr (gk g))

def ρ : Representation ℂ G V where
  toFun g :=
    { toFun := fun f => ⟨actF g f.1, actF_cyl g f.2⟩
      map_add' := fun a b => Subtype.ext (funext fun x => by simp [actF, mul_add])
      map_smul' := fun c a => Subtype.ext (funext fun x => by
        simp [actF]; ring) }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => by simp [actF])
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [actF, sgn_add, add_assoc]; ring)

@[simp] lemma ρ_val (g : G) (f : V) (x : K) :
    ((ρ g f : V) : K → ℂ) x = sgn (hv (gh g) x) * (f : K → ℂ) (x + gk g) := rfl

lemma smooth : OMA.S_mo_289923.IsSmooth ρ := by
  intro v
  obtain ⟨n, hn⟩ := v.2
  let U : Subgroup G :=
    { carrier := {g | hv (gh g) = 0 ∧ ∀ i < n, gk g i = 0}
      mul_mem' := by
        intro a b ha hb
        refine ⟨funext fun x => ?_, fun i hi => ?_⟩
        · simp [ha.1, hb.1]
        · simp [ha.2 i hi, hb.2 i hi]
      one_mem' := ⟨funext fun x => rfl, fun i _ => rfl⟩
      inv_mem' := by
        intro a ha
        refine ⟨funext fun x => ?_, fun i hi => ?_⟩
        · simp [ha.1]
        · simp [ha.2 i hi] }
  refine ⟨U, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro g hg
    filter_upwards [eventually_eq_discrete continuous_gh g,
      eventually_coords continuous_gk g n] with q h1 h3
    exact ⟨by rw [h1]; exact hg.1, fun i hi => by rw [h3 i hi]; exact hg.2 i hi⟩
  · intro g hg
    apply Subtype.ext
    funext x
    rw [ρ_val, hg.1]
    simp only [Pi.zero_apply, sgn_zero, one_mul]
    exact hn _ _ (fun i hi => by simp [hg.2 i hi])

/-- Indicator of the cylinder `{x | ∀ i < m, x i = y i}`. -/
def ind (y : K) (m : ℕ) (x : K) : ℂ := if ∀ i < m, x i = y i then 1 else 0

lemma ind_cyl (y : K) (m : ℕ) : IsCyl (ind y m) :=
  ⟨m, fun x z h => by
    unfold ind
    have : (∀ i < m, x i = y i) ↔ (∀ i < m, z i = y i) :=
      ⟨fun h' i hi => (h i hi) ▸ h' i hi, fun h' i hi => (h i hi).symm ▸ h' i hi⟩
    simp only [this]⟩

lemma ind_zero (y x : K) : ind y 0 x = 1 := by simp [ind]

lemma ind_succ (y : K) (m : ℕ) (x : K) :
    ind y (m + 1) x = if x m = y m then ind y m x else 0 := by
  unfold ind
  by_cases h : ∀ i < m, x i = y i
  · by_cases hm : x m = y m
    · have : ∀ i < m + 1, x i = y i := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact h i hi
        · exact hi ▸ hm
      rw [if_pos this, if_pos hm, if_pos h]
    · have : ¬ ∀ i < m + 1, x i = y i := fun h' => hm (h' m (Nat.lt_succ_self m))
      rw [if_neg this, if_neg hm]
  · have : ¬ ∀ i < m + 1, x i = y i := fun h' => h (fun i hi => h' i (Nat.lt_succ_of_lt hi))
    rw [if_neg this, if_neg h]
    split_ifs <;> rfl

lemma sgn_ne (a : ZMod 2) (h : a ≠ 0) : sgn a = -1 := by
  have h1 : a.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have h2 : a.val < 2 := ZMod.val_lt a
  have : a.val = 1 := by omega
  simp [sgn, this]

/-- Invariance under `HT` gives invariance under multiplication by cylinder indicators. -/
lemma cut_mem (W : Submodule ℂ V) (hW : OMA.S_mo_289923.IsInvariant ρ Hs W)
    (f : V) (hf : f ∈ W) (y : K) (m : ℕ) :
    (⟨fun x => ind y m x * (f : K → ℂ) x,
      (ind_cyl y m).map₂ (· * ·) f.2⟩ : V) ∈ W := by
  induction m with
  | zero =>
    convert hf using 1
    exact Subtype.ext (funext fun x => by simp [ind_zero])
  | succ m ih =>
    let g : G := mkG (mkH (fun x => x m - y m) ((isCyl_coord m).map (· - y m))) 0
    have hg : g ∈ Hs := rfl
    have h1 := hW g hg _ ih
    have h2 := W.smul_mem (1 / 2 : ℂ) (W.add_mem ih h1)
    convert h2 using 1
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul, Submodule.coe_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, ρ_val]
    simp only [g, gh_mkG, gk_mkG, hv_mkH, add_zero]
    rw [ind_succ]
    by_cases hm : x m = y m
    · simp [hm]; ring
    · rw [sgn_ne _ (sub_ne_zero.2 hm)]
      simp [hm]

def one : V := ⟨fun _ => 1, isCyl_const 1⟩

lemma irreducible : OMA.S_mo_289923.IsIrreducible ρ := by
  refine ⟨⟨⟨one, 0, fun h => by
    have := congrFun (congrArg Subtype.val h) 0
    simp [one] at this⟩⟩, ?_⟩
  intro W hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  have hWs : OMA.S_mo_289923.IsInvariant ρ Hs W := fun g _ v hv => hW g trivial v hv
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨x0, hx0⟩ : ∃ x0, (v : K → ℂ) x0 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv0 (Subtype.ext (funext hc))
  obtain ⟨n, hn⟩ := v.2
  rw [eq_top_iff]
  intro u _
  obtain ⟨m, hm⟩ := u.2
  set N := max n m with hN
  have hind0 : (⟨ind x0 N, ind_cyl x0 N⟩ : V) ∈ W := by
    have h1 := W.smul_mem ((v : K → ℂ) x0)⁻¹ (cut_mem W hWs v hvW x0 N)
    convert h1 using 1
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    unfold ind
    split_ifs with h
    · rw [cyl_mono hn (le_max_left n m) x x0 h]
      field_simp
    · simp
  have hind : ∀ y : K, (⟨ind y N, ind_cyl y N⟩ : V) ∈ W := by
    intro y
    have h1 := hW (mkG (mkH (fun _ => 0) (isCyl_const 0)) (x0 - y)) trivial _ hind0
    convert h1 using 1
    apply Subtype.ext
    funext x
    simp only [ρ_val, gh_mkG, gk_mkG, hv_mkH, sgn_zero, one_mul]
    unfold ind
    have : (∀ i < N, x i = y i) ↔ (∀ i < N, (x + (x0 - y)) i = x0 i) := by
      refine forall₂_congr fun i _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      constructor
      · intro h; rw [h]; ring
      · intro h; linear_combination h
    simp only [this]
  let ext : (Fin N → ZMod 2) → K := fun p i => if h : i < N then p ⟨i, h⟩ else 0
  have key : u = ∑ p : Fin N → ZMod 2,
      ((u : K → ℂ) (ext p)) • (⟨ind (ext p) N, ind_cyl _ N⟩ : V) := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (fun i : Fin N => x i)]
    · simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hx : ∀ i < N, x i = ext (fun i : Fin N => x i) i := by
        intro i hi; simp [ext, hi]
      rw [show ind (ext fun i : Fin N => x i) N x = 1 by unfold ind; rw [if_pos hx]]
      rw [mul_one]
      exact (cyl_mono hm (le_max_right n m) _ _ (fun i hi => (hx i hi).symm)).symm
    · intro p _ hp
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have : ¬ ∀ i < N, x i = ext p i := by
        intro h
        apply hp
        funext j
        have := h j j.2
        simp only [ext, j.2, dite_true] at this
        exact this.symm
      simp [ind, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [key]
  exact W.sum_mem fun p _ => W.smul_mem _ (hind _)

lemma not_cr : ¬ OMA.S_mo_289923.IsCompletelyReducibleOn ρ Hs := by
  intro hcr
  let W0 : Submodule ℂ V :=
    { carrier := {f | (f : K → ℂ) 0 = 0}
      add_mem' := by intro a b ha hb; simp_all
      zero_mem' := rfl
      smul_mem' := by intro c a ha; simp_all }
  have hinv : OMA.S_mo_289923.IsInvariant ρ Hs W0 := by
    intro g hg v hv
    have hg' : gk g = 0 := hg
    have hv' : (v : K → ℂ) 0 = 0 := hv
    show ((ρ g v : V) : K → ℂ) 0 = 0
    rw [ρ_val, hg', add_zero, hv', mul_zero]
  obtain ⟨W', hW', hc⟩ := hcr W0 hinv
  have hone : one ∈ W0 ⊔ W' := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hone
  have hb0 : (b : K → ℂ) 0 = 1 := by
    have h1 := congrFun (congrArg Subtype.val hab) 0
    have ha' : (a : K → ℂ) 0 = 0 := ha
    simp only [Submodule.coe_add, Pi.add_apply, ha', zero_add] at h1
    exact h1
  obtain ⟨n, hn⟩ := b.2
  let y : K := fun i => if i = n then 1 else 0
  have hcut := cut_mem W' hW' b hb y (n + 1)
  let e : V := ⟨ind y (n + 1), ind_cyl y (n + 1)⟩
  have he : (⟨fun x => ind y (n + 1) x * (b : K → ℂ) x,
      (ind_cyl y (n + 1)).map₂ (· * ·) b.2⟩ : V) = e := by
    apply Subtype.ext
    funext x
    show ind y (n + 1) x * (b : K → ℂ) x = ind y (n + 1) x
    unfold ind
    split_ifs with h
    · rw [one_mul, hn x 0 (fun i hi => by
        rw [h i (Nat.lt_succ_of_lt hi)]; simp [y, Nat.ne_of_lt hi]), hb0]
    · simp
  rw [he] at hcut
  have heW0 : e ∈ W0 := by
    show ind y (n + 1) 0 = 0
    have : ¬ ∀ i < n + 1, (0 : K) i = y i := by
      intro h
      have := h n (Nat.lt_succ_self n)
      simp [y] at this
    unfold ind
    rw [if_neg this]
  have := Submodule.disjoint_def.1 hc.disjoint e heW0 hcut
  have h2 := congrFun (congrArg Subtype.val this) y
  have : ind y (n + 1) y = 1 := by simp [ind]
  simp only [e, ZeroMemClass.coe_zero, Pi.zero_apply] at h2
  rw [this] at h2
  exact one_ne_zero h2

end OMA.P_mo_289923

open OMA.P_mo_289923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289923.main) := by
  intro hmain
  exact not_cr (@hmain G _ _ _ _ _ _ Hs Hs_normal Hs_closed quot_compact quot_t2 quot_td
    V _ _ ρ smooth irreducible)
