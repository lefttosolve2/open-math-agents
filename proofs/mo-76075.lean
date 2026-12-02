import OMAStatements.S_mo_76075

-- Problem: mo-76075 (statement written in this run, statements/mo-76075.lean)
-- Credit: @julianibarz

namespace MO76075

open scoped BigOperators
open Filter Set

structure Network (V : Type) where
  a : V → ℝ
  b : V → ℝ
  c : V → V → ℝ

noncomputable def bit (x : Bool) : ℝ := if x then 1 else 0

lemma bit_nonneg (x : Bool) : 0 ≤ bit x := by cases x <;> norm_num [bit]

noncomputable def slope {V : Type} [Fintype V] (G : Network V) (x : V → Bool) :=
  ∑ i, G.b i * bit (x i)

noncomputable def energy {V : Type} [Fintype V] (G : Network V)
    (x : V → Bool) (t : ℝ) :=
  (∑ i, (G.a i + G.b i * t) * bit (x i)) +
    ∑ i, ∑ j, G.c i j * bit (x i) * bit (x j)

lemma energy_affine {V : Type} [Fintype V] (G : Network V) (x : V → Bool) (t : ℝ) :
    energy G x t = energy G x 0 + slope G x * t := by
  unfold energy slope
  simp only [mul_zero, add_zero, Finset.sum_mul, add_mul]
  rw [Finset.sum_add_distrib]
  have he : (∑ i, G.b i * t * bit (x i)) = ∑ i, G.b i * bit (x i) * t := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

/-- Two minimizing assignments with distinct affine slopes certify a corner. -/
def Corner {V : Type} [Fintype V] (G : Network V) (t : ℝ) : Prop :=
  ∃ x y : V → Bool, slope G x ≠ slope G y ∧
    (∀ z, energy G x t ≤ energy G z t) ∧
    (∀ z, energy G y t ≤ energy G z t)

lemma corner_breakpoint {n : ℕ} (G : Network (Fin n)) {t : ℝ} (h : Corner G t) :
    t ∈ OMA.S_mo_76075.breakpoints G.a G.b G.c := by
  classical
  rcases h with ⟨x, y, hxy, hx, hy⟩
  let g := OMA.S_mo_76075.f G.a G.b G.c
  change ¬ DifferentiableAt ℝ g t
  intro hd
  have hle (z : Fin n → Bool) (s : ℝ) : g s ≤ energy G z s := by
    exact Finset.inf'_le _ (Finset.mem_univ z)
  have heq (z : Fin n → Bool) (hz : ∀ w, energy G z t ≤ energy G w t) :
      g t = energy G z t := by
    apply le_antisymm (hle z t)
    exact Finset.le_inf' _ _ fun w _ => hz w
  have hs (z : Fin n → Bool) (hz : ∀ w, energy G z t ≤ energy G w t) :
      deriv g t = slope G z := by
    have hmax : IsLocalMax (fun s => g s - energy G z s) t :=
      Filter.Eventually.of_forall fun s => by
        change g s - energy G z s ≤ g t - energy G z t
        rw [heq z hz, sub_self]
        exact sub_nonpos.mpr (hle z s)
    have hdz : HasDerivAt (energy G z) (slope G z) t := by
      have hfun : energy G z = (fun s => energy G z 0 + slope G z * s) :=
        funext (energy_affine G z)
      rw [hfun]
      simpa using ((hasDerivAt_id t).const_mul (slope G z)).const_add (energy G z 0)
    have hzero := hmax.deriv_eq_zero
    change deriv (g - energy G z) t = 0 at hzero
    rw [(hd.hasDerivAt.sub hdz).deriv] at hzero
    exact sub_eq_zero.mp hzero
  exact hxy ((hs x hx).symm.trans (hs y hy))

noncomputable def base : Network Unit := ⟨fun _ => 0, fun _ => 1, fun _ _ => 0⟩

lemma base_corner : Corner base 0 := by
  refine ⟨fun _ => false, fun _ => true, ?_, ?_, ?_⟩ <;>
    simp [energy, slope, base, bit]

lemma transported {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V)
    (G : Network V) {t : ℝ} (h : Corner G t) :
    Corner ⟨G.a ∘ e, G.b ∘ e, fun i j => G.c (e i) (e j)⟩ t := by
  classical
  let H : Network U := ⟨G.a ∘ e, G.b ∘ e, fun i j => G.c (e i) (e j)⟩
  change Corner H t
  have hs (x : V → Bool) : slope H (x ∘ e) = slope G x :=
    e.sum_comp (fun i => G.b i * bit (x i))
  have he (x : V → Bool) : energy H (x ∘ e) t = energy G x t := by
    unfold energy
    dsimp [H, Function.comp_def]
    rw [e.sum_comp (fun i => (G.a i + G.b i * t) * bit (x i))]
    have hinner (i : U) := e.sum_comp (fun j => G.c (e i) j * bit (x (e i)) * bit (x j))
    simp_rw [hinner]
    rw [e.sum_comp (fun i => ∑ j, G.c i j * bit (x i) * bit (x j))]
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  have hm (w : U → Bool) : w = (w ∘ e.symm) ∘ e := by
    ext i
    simp
  refine ⟨x ∘ e, y ∘ e, by rwa [hs, hs], ?_, ?_⟩
  · intro w
    rw [he, hm w, he]
    exact hx _
  · intro w
    rw [he, hm w, he]
    exact hy _


noncomputable def ctrlCoeff {V : Type} (G : Network V) (q : Bool) (i : V) : ℝ :=
  (if q then -2 else 2) * G.b i - 2 * |G.b i|

noncomputable def ctrl {V : Type} [Fintype V] (G : Network V) (q : Bool)
    (x : V → Bool) : ℝ := ∑ i, ctrlCoeff G q i * bit (x i)

noncomputable def ctrlBound {V : Type} [Fintype V] (G : Network V) : ℝ :=
  ∑ i, 4 * |G.b i|

noncomputable def force {V : Type} [Fintype V] (G : Network V) : ℝ :=
  4 * (ctrlBound G + 1)

lemma ctrlCoeff_bounds {V : Type} (G : Network V) (q : Bool) (i : V) :
    -(4 * |G.b i|) ≤ ctrlCoeff G q i ∧ ctrlCoeff G q i ≤ 0 := by
  have h₁ := le_abs_self (G.b i)
  have h₂ := neg_abs_le (G.b i)
  cases q <;> simp [ctrlCoeff] <;> constructor <;> linarith

lemma ctrl_bounds {V : Type} [Fintype V] (G : Network V) (q : Bool)
    (x : V → Bool) : -ctrlBound G ≤ ctrl G q x ∧ ctrl G q x ≤ 0 := by
  unfold ctrl ctrlBound
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := ctrlCoeff_bounds G q i
    cases x i <;> simp [bit]
    exact h.1
  · apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonpos_of_nonneg (ctrlCoeff_bounds G q i).2 (bit_nonneg _)

lemma force_pos {V : Type} [Fintype V] (G : Network V) : 0 < force G := by
  unfold force ctrlBound
  positivity

-- The two controls activate on opposite sides of the parameter interval.
noncomputable def grow {V : Type} [Fintype V] (G : Network V) : Network (Bool ⊕ V) where
  a := Sum.elim (fun _ => 0) (fun i => G.a i + 2 * |G.b i|)
  b := Sum.elim (fun q => if q then -force G else force G) (fun i => 4 * G.b i)
  c
    | .inl q, .inr j => ctrlCoeff G q j
    | .inr i, .inr j => G.c i j
    | _, _ => 0

lemma grow_nonpos {V : Type} [Fintype V] (G : Network V)
    (h : ∀ i j, G.c i j ≤ 0) : ∀ u v, (grow G).c u v ≤ 0 := by
  intro u v
  cases u <;> cases v
  · exact le_rfl
  · exact (ctrlCoeff_bounds G _ _).2
  · exact le_rfl
  · exact h _ _

def preset {V : Type} (q : Bool) (x : V → Bool) : Bool ⊕ V → Bool :=
  Sum.elim (fun r => if q then r else !r) x

lemma grow_energy {V : Type} [Fintype V] (G : Network V)
    (w : Bool ⊕ V → Bool) (t : ℝ) :
    let x := w ∘ Sum.inr
    energy (grow G) w t =
      energy G x (4 * t) + (∑ i, (2 * |G.b i|) * bit (x i)) +
      (force G * t + ctrl G false x) * bit (w (.inl false)) +
      (-force G * t + ctrl G true x) * bit (w (.inl true)) := by
  dsimp
  have hlin :
      (∑ i, (G.a i + 2 * |G.b i| + 4 * G.b i * t) * bit (w (.inr i))) =
        (∑ i, (G.a i + G.b i * (4 * t)) * bit (w (.inr i))) +
          ∑ i, 2 * |G.b i| * bit (w (.inr i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hquad (q : Bool) :
      (∑ i, ctrlCoeff G q i * bit (w (.inl q)) * bit (w (.inr i))) =
        ctrl G q (w ∘ Sum.inr) * bit (w (.inl q)) := by
    rw [ctrl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply]
    ring
  unfold energy
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, grow, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
    zero_add, Function.comp_apply]
  rw [hlin, hquad true, hquad false]
  ring

lemma grow_preset_energy {V : Type} [Fintype V] (G : Network V)
    (q : Bool) (x : V → Bool) (t : ℝ) :
    energy (grow G) (preset q x) t =
      energy G x (4 * t + (if q then -2 else 2)) +
        (if q then -force G else force G) * t := by
  have hshift (d : ℝ) : energy G x (4 * t + d) =
      energy G x (4 * t) + ∑ i, d * G.b i * bit (x i) := by
    unfold energy
    have he :
        (∑ i, (G.a i + G.b i * (4 * t + d)) * bit (x i)) =
          (∑ i, (G.a i + G.b i * (4 * t)) * bit (x i)) +
            ∑ i, d * G.b i * bit (x i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [he]
    ring
  cases q <;> rw [grow_energy] <;>
    simp only [preset, Sum.elim_inr, Sum.elim_inl, Function.comp_def, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, bit,
      mul_zero, mul_one, add_zero, hshift, ctrl, ctrlCoeff] <;>
    simp only [sub_mul, Finset.sum_sub_distrib] <;> ring

lemma grow_slope {V : Type} [Fintype V] (G : Network V) (q : Bool) (x : V → Bool) :
    slope (grow G) (preset q x) =
       4 * slope G x + (if q then -force G else force G) := by
  have h := energy_affine (grow G) (preset q x) 1
  rw [grow_preset_energy, grow_preset_energy] at h
  simp only [mul_zero, mul_one, zero_add, add_zero] at h
  rw [energy_affine G x (4 + _), energy_affine G x (if q then -2 else 2)] at h
  linarith

lemma bit_min_false (a : ℝ) (h : 0 ≤ a) (z : Bool) : 0 ≤ a * bit z :=
  mul_nonneg h (bit_nonneg z)

lemma bit_min_true (a : ℝ) (h : a ≤ 0) (z : Bool) : a ≤ a * bit z := by
  cases z <;> simp [bit, h]

lemma grow_min {V : Type} [Fintype V] (G : Network V) (q : Bool)
    (w : Bool ⊕ V → Bool) (t : ℝ) (ht : if q then 1 / 4 < t else t < -(1 / 4)) :
    energy (grow G) (preset q (w ∘ Sum.inr)) t ≤ energy (grow G) w t := by
  let x := w ∘ Sum.inr
  have hl := ctrl_bounds G false x
  have hr := ctrl_bounds G true x
  have hf := force_pos G
  cases q
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht
    have hprod : force G * t < force G * (-(1 / 4)) := mul_lt_mul_of_pos_left ht hf
    have hleft : force G * t + ctrl G false x ≤ 0 := by
      linarith [hl.2, mul_neg_of_pos_of_neg hf (show t < 0 by linarith)]
    have hright : 0 ≤ -force G * t + ctrl G true x := by
      dsimp [force] at hprod ⊢
      linarith
    have hL := bit_min_true _ hleft (w (.inl false))
    have hR := bit_min_false _ hright (w (.inl true))
    rw [grow_energy, grow_energy]
    simp only [preset, Sum.elim_inl, Sum.elim_inr, Function.comp_def,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, bit,
      mul_zero, mul_one, add_zero]
    simp only [x, Function.comp_def, bit] at hL hR
    linarith only [hL, hR]
  · simp only [↓reduceIte] at ht
    have hprod : force G * (1 / 4) < force G * t := mul_lt_mul_of_pos_left ht hf
    have hleft : 0 ≤ force G * t + ctrl G false x := by
      dsimp [force] at hprod ⊢
      linarith
    have hright : -force G * t + ctrl G true x ≤ 0 := by
      linarith [hr.2, mul_pos hf (show 0 < t by linarith)]
    have hL := bit_min_false _ hleft (w (.inl false))
    have hR := bit_min_true _ hright (w (.inl true))
    rw [grow_energy, grow_energy]
    simp only [preset, Sum.elim_inl, Sum.elim_inr, Function.comp_def,
      Bool.false_eq_true, ↓reduceIte, bit, mul_zero, mul_one, add_zero]
    simp only [x, Function.comp_def, bit] at hL hR
    linarith only [hL, hR]

lemma grow_corner {V : Type} [Fintype V] (G : Network V) (q : Bool)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (h : Corner G s) :
    Corner (grow G) ((s - (if q then -2 else 2)) / 4) := by
  let d : ℝ := if q then -2 else 2
  let t := (s - d) / 4
  change Corner (grow G) t
  have ht : if q then 1 / 4 < t else t < -(1 / 4) := by
    obtain ⟨h₁, h₂⟩ := hs
    cases q <;> simp [t, d] <;> linarith
  have hshift : 4 * t + d = s := by dsimp [t]; ring
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  have hm (z : V → Bool) (hz : ∀ v, energy G z s ≤ energy G v s) (w : Bool ⊕ V → Bool) :
      energy (grow G) (preset q z) t ≤ energy (grow G) w t := by
    apply le_trans _ (grow_min G q w t ht)
    rw [grow_preset_energy, grow_preset_energy]
    change energy G z (4 * t + d) + _ ≤ energy G _ (4 * t + d) + _
    rw [hshift]
    exact add_le_add_left (hz _) _
  refine ⟨preset q x, preset q y,?_, hm x hx, hm y hy⟩
  intro he
  rw [grow_slope, grow_slope] at he
  apply hxy
  linarith

def vertices : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool ⊕ vertices k

instance vertexFintype : (k : ℕ) → Fintype (vertices k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeSum Bool (vertices k) inferInstance (vertexFintype k)

lemma vertices_card (k : ℕ) : Fintype.card (vertices k) = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Bool ⊕ vertices k) = _
    rw [Fintype.card_sum, ih]
    simp
    omega

-- Each step embeds the two shifted copies in disjoint subintervals of (-1, 1).
lemma dense (k : ℕ) : ∃ (G : Network (vertices k)) (S : Finset ℝ),
    (∀ i j, G.c i j ≤ 0) ∧ S.card = 2 ^ k ∧
      ∀ t ∈ S, t ∈ Ioo (-1 : ℝ) 1 ∧ Corner G t := by
  classical
  induction k with
  | zero =>
    refine ⟨base, {0}, fun _ _ => le_rfl, by simp, ?_⟩
    intro t ht
    simp at ht
    subst t
    exact ⟨by norm_num, base_corner⟩
  | succ k ih =>
    obtain ⟨G, S, hG, hcard, hS⟩ := ih
    let eₗ : ℝ ↪ ℝ := ⟨fun s => (s - 2) / 4, fun x y h => by dsimp at h; linarith⟩
    let eᵣ : ℝ ↪ ℝ := ⟨fun s => (s + 2) / 4, fun x y h => by dsimp at h; linarith⟩
    have hdis : Disjoint (S.map eₗ) (S.map eᵣ) := by
      refine Finset.disjoint_left.mpr ?_
      intro t htₗ htᵣ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp htₗ
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp htᵣ
      have hx' := (hS x hx).1.2
      have hy' := (hS y hy).1.1
      change (y + 2) / 4 = (x - 2) / 4 at he
      linarith
    refine ⟨grow G, S.map eₗ ∪ S.map eᵣ, grow_nonpos G hG, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_map, hcard, pow_succ]
      omega
    · intro t ht
      rcases Finset.mem_union.mp ht with hl | hr
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨⟨hx₁, hx₂⟩, hc⟩ := hS x hx
        exact ⟨⟨by change -1 < (x - 2) / 4; linarith, by change (x - 2) / 4 < 1; linarith⟩,
          grow_corner G false ⟨hx₁, hx₂⟩ hc⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hr
        obtain ⟨⟨hx₁, hx₂⟩, hc⟩ := hS x hx
        refine ⟨⟨by change -1 < (x + 2) / 4; linarith, by change (x + 2) / 4 < 1; linarith⟩, ?_⟩
        change Corner (grow G) ((x + 2) / 4)
        simpa [sub_neg_eq_add] using grow_corner G true ⟨hx₁, hx₂⟩ hc


lemma select_pair {V : Type} [Fintype V] [DecidableEq V] (d : V → V) (c : V → ℝ)
    (x : V → Bool) :
    (∑ u, ∑ v, (if v = d u then c u else 0) * bit (x u) * bit (x v)) =
      ∑ u, c u * bit (x u) * bit (x (d u)) := by
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ v, if v = d u then c u * bit (x u) * bit (x v) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp_all
    _ = _ := by simp

abbrev Grid (m : ℕ) := Fin (m + 1) × Fin (m + 1)

def cycle {m : ℕ} : Equiv.Perm (Grid m) := Equiv.prodCongr (Equiv.refl _) (finRotate _)

def swapGrid {m : ℕ} (u : Grid m) : Grid m := (u.2, u.1)

def liftRow {m : ℕ} (x : Fin (m + 1) → Bool) (u : Grid m) : Bool := x u.1

-- The ordered pair (i, j) uses copies (i, j) and (j, i) for its interaction.
noncomputable def raw {m : ℕ} (G : Network (Fin (m + 1))) : Network (Grid m) where
  a u := if u.2 = 0 then G.a u.1 else 0
  b u := if u.2 = 0 then G.b u.1 else 0
  c u v := if v = swapGrid u then G.c u.1 u.2 else 0

noncomputable def mass {V : Type} [Fintype V] (G : Network V) : ℝ :=
  (∑ u, (|G.a u| + |G.b u|)) + ∑ u, ∑ v, |G.c u v|

lemma mass_nonneg {V : Type} [Fintype V] (G : Network V) : 0 ≤ mass G := by
  unfold mass
  positivity

lemma lower_energy {V : Type} [Fintype V] (G : Network V) (x : V → Bool) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : -mass G ≤ energy G x t := by
  have ht' : |t| ≤ 1 := abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have ha (u : V) : -(|G.a u| + |G.b u|) ≤ (G.a u + G.b u * t) * bit (x u) := by
    have hb : |G.b u * t| ≤ |G.b u| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left ht' (abs_nonneg (G.b u))
    cases x u <;> simp [bit] <;>
      linarith [abs_nonneg (G.a u), abs_nonneg (G.b u), neg_abs_le (G.a u),
        neg_abs_le (G.b u * t)]
  have hc (u v : V) : -|G.c u v| ≤ G.c u v * bit (x u) * bit (x v) := by
    cases x u <;> cases x v <;> simp [bit, neg_abs_le]
  unfold mass energy
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  apply add_le_add
  · exact Finset.sum_le_sum fun u _ => ha u
  · apply Finset.sum_le_sum
    intro u _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => hc u v

lemma raw_energy {m : ℕ} (G : Network (Fin (m + 1)))
    (x : Fin (m + 1) → Bool) (t : ℝ) :
    energy (raw G) (liftRow x) t = energy G x t := by
  unfold energy
  congr 1
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j : Fin (m + 1), if j = 0 then (G.a i + G.b i * t) * bit (x i) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = 0 <;> simp [raw, liftRow, hj]
      _ = _ := by simp
  · change (∑ u, ∑ v, (if v = swapGrid u then G.c u.1 u.2 else 0) *
          bit (liftRow x u) * bit (liftRow x v)) = _
    rw [select_pair, Fintype.sum_prod_type]
    rfl

-- Penalize unequal cyclic neighbors enough to enforce agreement along each row.
noncomputable def penalized {m : ℕ} (G : Network (Fin (m + 1))) : Network (Grid m) :=
  let R := raw G
  let M := mass R + 1
  ⟨fun u => R.a u + 2 * M, R.b, fun u v => R.c u v + if v = cycle u then -(2 * M) else 0⟩

lemma penalized_energy {m : ℕ} (G : Network (Fin (m + 1)))
    (x : Grid m → Bool) (t : ℝ) :
    energy (penalized G) x t =
      energy (raw G) x t + (mass (raw G) + 1) *
        ∑ u, (bit (x u) - bit (x (cycle u))) ^ 2 := by
  let R := raw G
  let M := mass R + 1
  let z : Grid m → ℝ := fun u => bit (x u)
  have hbit (u : Grid m) : z u ^ 2 = z u := by
    dsimp [z]
    cases x u <;> norm_num [bit]
  have hpen :
      (∑ u, (z u - z (cycle u)) ^ 2) =
        2 * (∑ u, z u) - 2 * (∑ u, z u * z (cycle u)) := by
    calc
      _ = ∑ u, (z u + z (cycle u) - 2 * (z u * z (cycle u))) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [sub_sq, hbit, hbit]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp cycle z]
        ring
  have hlin :
      (∑ u, (R.a u + 2 * M + R.b u * t) * z u) =
        (∑ u, (R.a u + R.b u * t) * z u) + 2 * M * (∑ u, z u) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hcross :
      (∑ u : Grid m, ∑ v : Grid m, (if v = cycle u then -(2*M) else 0) * z u * z v) =
        -(2*M) * (∑ u, z u * z (cycle u)) := by
    change (∑ u : Grid m, ∑ v : Grid m, (if v = cycle u then -(2*M) else 0) *
        bit (x u) * bit (x v)) = _
    rw [select_pair, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    change -(2*M) * z u * z (cycle u) = -(2*M) * (z u * z (cycle u))
    ring
  have hquad :
      (∑ u, ∑ v, (R.c u v + if v = cycle u then -(2*M) else 0) * z u * z v) =
        (∑ u, ∑ v, R.c u v * z u * z v) -
          2*M * (∑ u, z u * z (cycle u)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hcross]
    ring
  change (∑ u, (R.a u + 2*M + R.b u * t) * z u) +
      (∑ u, ∑ v, (R.c u v + if v = cycle u then -(2*M) else 0) * z u * z v) =
      ((∑ u, (R.a u + R.b u * t) * z u) + ∑ u, ∑ v, R.c u v * z u * z v) +
        M * (∑ u, (z u - z (cycle u)) ^ 2)
  rw [hlin, hquad, hpen]
  ring

lemma penalized_lift {m : ℕ} (G : Network (Fin (m + 1)))
    (x : Fin (m + 1) → Bool) (t : ℝ) :
    energy (penalized G) (liftRow x) t = energy G x t := by
  rw [penalized_energy, raw_energy]
  have he (u : Grid m) : liftRow x (cycle u) = liftRow x u := rfl
  simp [he]

lemma lift_slope {m : ℕ} (G : Network (Fin (m + 1))) (x : Fin (m + 1) → Bool) :
    slope (penalized G) (liftRow x) = slope G x := by
  have h := energy_affine (penalized G) (liftRow x) 1
  rw [penalized_lift, penalized_lift, energy_affine G x 1] at h
  linarith

lemma constant_rows {m : ℕ} (x : Grid m → Bool)
    (h : ∀ u, x u = x (cycle u)) :
    x = liftRow (fun i => x (i, 0)) := by
  funext u
  obtain ⟨i, j⟩ := u
  suffices hh : ∀ (k : ℕ) (hk : k < m + 1), x (i,⟨k, hk⟩) = x (i, 0) by
    exact hh j j.isLt
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    have hkm : k < m := by omega
    have he := h (i,⟨k, by omega⟩)
    change x (i,⟨k, by omega⟩) = x (i, finRotate (m + 1) ⟨k, by omega⟩) at he
    rw [finRotate_of_lt hkm] at he
    exact he.symm.trans (ih (by omega))

lemma penalized_corner {m : ℕ} (G : Network (Fin (m + 1))) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (h : Corner G t) :
    Corner (penalized G) t := by
  classical
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  have hmin (z : Fin (m + 1) → Bool) (hz : ∀ w, energy G z t ≤ energy G w t)
      (w : Grid m → Bool) : energy (penalized G) (liftRow z) t ≤ energy (penalized G) w t := by
    rw [penalized_lift]
    by_cases hw : ∀ u, w u = w (cycle u)
    · rw [constant_rows w hw, penalized_lift]
      exact hz _
    · push Not at hw
      obtain ⟨u, hu⟩ := hw
      have h1 : (bit (w u) - bit (w (cycle u))) ^ 2 = 1 := by
        cases hl : w u <;> cases hr : w (cycle u) <;> simp_all [bit]
      have hp : 1 ≤ ∑ v : Grid m, (bit (w v) - bit (w (cycle v))) ^ 2 :=
        by
          rw [← h1]
          apply Finset.single_le_sum _ (Finset.mem_univ u)
          intro v _
          positivity
      have hzero : energy G (fun _ => false) t = 0 := by simp [energy, bit]
      have hz0 := (hz (fun _ => false)).trans_eq hzero
      have hl := lower_energy (raw G) w ht
      have hm : 0 ≤ mass (raw G) + 1 := by linarith [mass_nonneg (raw G)]
      have hh := mul_le_mul_of_nonneg_left hp hm
      rw [penalized_energy]
      linarith
  exact ⟨liftRow x, liftRow y, by rwa [lift_slope, lift_slope], hmin x hx, hmin y hy⟩

lemma penalized_nonpos {m : ℕ} (G : Network (Fin (m + 1))) (h : ∀ i j, G.c i j ≤ 0) :
    ∀ u v, (penalized G).c u v ≤ 0 := by
  intro u v
  have hm : 0 ≤ mass (raw G) := mass_nonneg (raw G)
  change (if v = swapGrid u then G.c u.1 u.2 else 0) +
    (if v = cycle u then -(2 * (mass (raw G) + 1)) else 0) ≤ 0
  split <;> split <;> linarith [h u.1 u.2]

lemma penalized_neighbors {m : ℕ} (G : Network (Fin (m + 1))) (u v : Grid m)
    (h : (penalized G).c u v ≠ 0 ∨ (penalized G).c v u ≠ 0) :
    v = swapGrid u ∨ v = cycle u ∨ v = cycle.symm u := by
  by_contra! hn
  have hswap : u ≠ swapGrid v := by
    intro he
    apply hn.1
    rw [he]
    cases v
    rfl
  have hcycle : u ≠ cycle v := by
    intro he
    exact hn.2.2 (by rw [he, Equiv.symm_apply_apply])
  simp [penalized, raw, hn.1, hn.2.1, hswap, hcycle] at h

lemma ncard_le_three {V : Type} [Fintype V] (s : Set V) (a b c : V)
    (h : ∀ v ∈ s, v = a ∨ v = b ∨ v = c) : s.ncard ≤ 3 := by
  classical
  let S : Finset V := {a, b, c}
  have hS : s ⊆ (S : Set V) := by
    intro v hv
    simpa [S] using h v hv
  have hc : S.card ≤ 3 := by
    have h₁ := Finset.card_insert_le a ({b, c} : Finset V)
    have h₂ := Finset.card_insert_le b ({c} : Finset V)
    simp only [Finset.card_singleton] at h₂
    dsimp [S]
    omega
  exact (Set.ncard_le_ncard hS).trans (by rwa [Set.ncard_coe_finset])


-- With degree fixed at three, the proposed bound grows polynomially in the depth.
lemma polynomial_eventually_small (p : Polynomial ℕ) :
    ∃ k : ℕ, p.eval ((2 * k + 1) * (2 * k + 1)) * 2 ^ 3 < 2 ^ k := by
  let d := p.natDegree
  let C := ∑ i ∈ Finset.range (d + 1), p.coeff i
  let A := C * 9 ^ d * 2 ^ 3
  have hlim := (tendsto_const_nhds (x := (A : ℝ))).mul
    (tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (show (1 : ℝ) < 2 by norm_num))
  have hlim' : Tendsto (fun k : ℕ => (A : ℝ) * ((k : ℝ) ^ (2 * d) / (2 : ℝ) ^ k))
      atTop (nhds (0 : ℝ)) := by simpa only [mul_zero] using hlim
  have he : ∀ᶠ k : ℕ in atTop, (A : ℝ) * ((k : ℝ) ^ (2 * d) / (2 : ℝ) ^ k) < 1 :=
    (tendsto_order.mp hlim').2 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let k := max N 1
  have hk : 1 ≤ k := le_max_right _ _
  have hreal := hN k (le_max_left _ _)
  rw [← mul_div_assoc] at hreal
  have hstrict : A * k ^ (2 * d) < 2 ^ k := by
    have hr := (div_lt_iff₀ (show 0 < (2 : ℝ) ^ k by positivity)).mp hreal
    rw [one_mul] at hr
    exact_mod_cast hr
  let n := (2 * k + 1) * (2 * k + 1)
  have hn : 1 ≤ n := by
    dsimp [n]
    exact Nat.mul_pos (by omega) (by omega)
  have hprod : n ≤ 9 * (k * k) := by
    have hk' : 2 * k + 1 ≤ 3 * k := by omega
    calc n ≤ (3 * k) * (3 * k) := Nat.mul_le_mul hk' hk'
    _ = _ := by ring
  have hp : p.eval n ≤ C*n ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    change (∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i) ≤ C * n ^ d
    unfold C
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by
      have := Finset.mem_range.mp hi
      omega))
  have hpow : n ^ d ≤ 9 ^ d * k ^ (2 * d) := by
    calc
      _ ≤ (9 * (k * k)) ^ d := Nat.pow_le_pow_left hprod _
      _ = _ := by rw [mul_pow, ← pow_two, ← pow_mul]
  refine ⟨k, lt_of_le_of_lt ?_ hstrict⟩
  change p.eval n * 2 ^ 3 ≤ A * k ^ (2 * d)
  calc
    _ ≤ (C * n ^ d) * 2 ^ 3 := Nat.mul_le_mul_right _ hp
    _ ≤ (C * (9 ^ d * k ^ (2 * d))) * 2 ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = _ := by unfold A; ring

lemma sparse_witness (k : ℕ) :
    ∃ (G : Network (Fin ((2 * k + 1) * (2 * k + 1)))) (S : Finset ℝ),
      (∀ i j, G.c i j ≤ 0) ∧
      (∀ i, {j | G.c i j ≠ 0 ∨ G.c j i ≠ 0}.ncard ≤ 3) ∧
      S.card = 2 ^ k ∧ ∀ t ∈ S, Corner G t := by
  classical
  obtain ⟨D, S, hD, hS, hcorner⟩ := dense k
  let e : Fin (2 * k + 1) ≃ vertices k :=
    (finCongr (vertices_card k).symm).trans (Fintype.equivFin (vertices k)).symm
  let G : Network (Fin (2 * k + 1)) := ⟨D.a ∘ e, D.b ∘ e, fun i j => D.c (e i) (e j)⟩
  let P := penalized G
  have hcard : Fintype.card (Grid (2 * k)) = (2 * k + 1) * (2 * k + 1) := by
    rw [Fintype.card_prod]
    simp
  let j : Fin ((2 * k + 1) * (2 * k + 1)) ≃ Grid (2 * k) :=
    (finCongr hcard.symm).trans (Fintype.equivFin (Grid (2 * k))).symm
  let H : Network (Fin ((2 * k + 1) * (2 * k + 1))) :=
    ⟨P.a ∘ j, P.b ∘ j, fun u v => P.c (j u) (j v)⟩
  have hP : ∀ u v, P.c u v ≤ 0 :=
    penalized_nonpos G (fun i l => hD (e i) (e l))
  refine ⟨H, S, fun u v => hP (j u) (j v),?_, hS,?_⟩
  · intro u
    refine ncard_le_three _ (j.symm (swapGrid (j u))) (j.symm (cycle (j u)))
        (j.symm (cycle.symm (j u))) ?_
    intro v hv
    have hh := penalized_neighbors G (j u) (j v) hv
    rcases hh with h | h | h
    · left
      rw [← h, j.symm_apply_apply]
    · right
      left
      rw [← h, j.symm_apply_apply]
    · right
      right
      rw [← h, j.symm_apply_apply]
  · intro t ht
    obtain ⟨ht', hDt⟩ := hcorner t ht
    exact transported j P (penalized_corner G ht' (transported e D hDt))

end MO76075

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76075.main) := by
  classical
  rintro ⟨p, hp⟩
  obtain ⟨k, hk⟩ := MO76075.polynomial_eventually_small p
  obtain ⟨G, S, hG, hd, hcard, hS⟩ := MO76075.sparse_witness k
  have hS' : (↑S : Set ℝ) ⊆ OMA.S_mo_76075.breakpoints G.a G.b G.c :=
    fun t ht => MO76075.corner_breakpoint G (hS t ht)
  have hlow := Set.encard_mono hS'
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hlow
  have hhigh := hp _ 3 G.a G.b G.c hG hd
  exact (not_lt_of_ge (ENat.natCast_le_natCast.mpr hk.le)) (hhigh.trans_le' hlow)
