import OMAStatements.S_oeis_a385330
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicNorm

namespace Conjectures.RotatingStars

export OMA.S_oeis_a385330 (Star onGrid lastPoint nextOn nextPoint Scene step stage)

lemma ord (n : ℕ) : (stage n).current.order = n + 1 := by
  induction n with | zero => rfl | succ _ ih => exact congrArg (· + 1) ih

lemma on_last (s : Star) : onGrid s (lastPoint s) :=
  ⟨-1, by simp [lastPoint, sub_eq_add_neg, div_eq_mul_inv]⟩

lemma next_on (s : Star) (t : ℚ) : onGrid s (nextOn s t) :=
  ⟨⌊(t - s.phase) * s.order⌋ + 1, by simp [nextOn]⟩

lemma next_gt (s : Star) (t : ℚ) (h : 0 < s.order) : t < nextOn s t :=
  sub_lt_iff_lt_add'.mp <| (lt_div_iff₀ (by exact_mod_cast h)).mpr (Int.lt_floor_add_one _)

lemma next_min (s : Star) {t q : ℚ} (h : 0 < s.order) (ht : t < q) (hq : onGrid s q) :
    nextOn s t ≤ q := by
  obtain ⟨j, rfl⟩ := hq
  have hp : (0 : ℚ) < s.order := by exact_mod_cast h
  have hf : ⌊(t - s.phase) * s.order⌋ + 1 ≤ j :=
    Int.add_one_le_iff.mpr <| Int.floor_lt.mpr <| (lt_div_iff₀ hp).mp (by linarith)
  unfold nextOn; gcongr; exact_mod_cast hf

lemma next_le (c z : Star) (xs : List Star) (t : ℚ) (hz : z ∈ c :: xs) :
    nextPoint c xs t ≤ nextOn z t := by
  induction xs with
  | nil => rcases List.mem_singleton.mp hz with rfl; exact le_rfl
  | cons x xs ih =>
    rcases List.mem_cons.mp hz with rfl | h
    · exact (min_le_right _ _).trans (ih List.mem_cons_self)
    · rcases List.mem_cons.mp h with rfl | h
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih (List.mem_cons_of_mem _ h))

lemma next_mem (c : Star) (xs : List Star) (t : ℚ) :
    ∃ z ∈ c :: xs, nextPoint c xs t = nextOn z t := by
  induction xs with
  | nil => exact ⟨c, by simp, rfl⟩
  | cons x xs ih =>
    rcases le_total (nextOn x t) (nextPoint c xs t) with h | h
    · exact ⟨x, by simp, min_eq_left h⟩
    · obtain ⟨z, hz, e⟩ := ih
      exact ⟨z, by simp only [List.mem_cons] at *; tauto, (min_eq_right h).trans e⟩

lemma pos_ord (n : ℕ) : ∀ z ∈ (stage n).current :: (stage n).older, 0 < z.order := by
  induction n with
  | zero => intro z hz; simp [stage] at hz; subst z; decide
  | succ n ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · rw [ord]; omega
    · exact ih _ h

lemma advance (n : ℕ) :
    let c := (stage n).current
    let u := nextPoint c (stage n).older (lastPoint c)
    lastPoint c < u ∧ u ≤ c.phase := by
  dsimp only
  let c := (stage n).current
  have pos : 0 < c.order := by dsimp [c]; rw [ord]; omega
  refine ⟨?_, (next_le c c _ _ List.mem_cons_self).trans <| next_min _ pos ?_ ⟨0, by simp [c]⟩⟩
  · obtain ⟨z, hz, e⟩ := next_mem c (stage n).older (lastPoint c)
    exact e ▸ next_gt _ _ (pos_ord _ _ hz)
  · have : (0 : ℚ) < c.order := by exact_mod_cast pos
    change c.phase - 1 / c.order < c.phase; linarith [one_div_pos.mpr this]

lemma prev_bet (n : ℕ) (hn : 1 ≤ n) :
    lastPoint (stage (n + 1)).current < lastPoint (stage n).current ∧
    lastPoint (stage n).current < (stage (n + 1)).current.phase := by
  let c := (stage n).current; let l := lastPoint c; let u := nextPoint c (stage n).older l
  have h : l < u ∧ u ≤ c.phase := advance n
  have hn' : (1 : ℚ) < c.order := by dsimp [c]; rw [ord]; exact_mod_cast (by omega : 1 < n + 1)
  have gap : u - l ≤ 1 / c.order := by dsimp [l, lastPoint]; linarith [h.2]
  have sep : 1 / (c.order : ℚ) < 2 / (c.order + 1) :=
    (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  change (l + u) / 2 - 1 / ((c.order + 1 : ℕ) : ℚ) < l ∧ l < (l + u) / 2
  push_cast
  constructor <;> linarith [h.1, show 2 / (c.order + 1 : ℚ) = 2 * (1 / (c.order + 1)) by ring]

lemma frac_norm (j : ℤ) (m : ℕ) (hm : 0 < m) : padicNorm 2 ((j : ℚ) / m) ≤ m := by
  have h : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [padicNorm.div, div_eq_mul_inv, padicNorm.eq_zpow_of_nonzero h, ← padicValRat_of_nat]
  simp only [zpow_neg, inv_inv, zpow_natCast]
  exact (mul_le_mul_of_nonneg_right (padicNorm.of_int j) (by positivity)).trans <| by
    simpa using (show (2 : ℚ) ^ padicValNat 2 m ≤ m by exact_mod_cast Nat.le_of_dvd hm pow_padicValNat_dvd)

lemma glevel {s : Star} {e : ℕ} (pos : 0 < s.order) (hord : s.order < 2 ^ e)
    (hp : padicNorm 2 s.phase = (2 : ℚ) ^ e) {q : ℚ} (hq : onGrid s q) :
    padicNorm 2 q = (2 : ℚ) ^ e := by
  obtain ⟨j, rfl⟩ := hq
  have lt : padicNorm 2 ((j : ℚ) / s.order) < (2 : ℚ) ^ e :=
    (frac_norm j _ pos).trans_lt (by exact_mod_cast hord)
  rw [padicNorm.add_eq_max_of_ne (hp ▸ lt.ne'), hp, max_eq_left lt.le]

lemma ord_lt (t : ℕ) (h : 2 ≤ t) : t + 1 < 2 ^ t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with | zero => decide | succ r ih => rw [← add_assoc, pow_succ]; omega

lemma nb_old (t : ℕ) (ht : 1 ≤ t) :
    let s := stage (t + 1)
    ∃ z ∈ s.older, onGrid z (nextPoint s.current s.older (lastPoint s.current)) := by
  let s := stage (t + 1); let l := lastPoint s.current; let u := nextPoint s.current s.older l
  have bet := prev_bet t ht
  have posp : 0 < (stage t).current.order := by rw [ord]; omega
  have pos : (0 : ℚ) < s.current.order := by dsimp [s]; rw [ord]; positivity
  have less : u < s.current.phase :=
    ((next_le s.current _ s.older l (List.mem_cons_of_mem _ List.mem_cons_self)).trans
      (next_min _ posp bet.1 (on_last _))).trans_lt bet.2
  have gt : l < u := (advance (t + 1)).1
  obtain ⟨z, hz, e⟩ := next_mem s.current s.older l
  rcases List.mem_cons.mp hz with rfl | mem
  · exfalso
    obtain ⟨j, hj⟩ : onGrid s.current u := by dsimp [u]; rw [e]; exact next_on _ _
    unfold l lastPoint at gt; rw [hj] at gt less
    have a : (-1 : ℤ) < j := by
      exact_mod_cast (div_lt_div_iff_of_pos_right pos).mp
        (by rw [neg_div]; linarith : (-1 : ℚ) / s.current.order < j / s.current.order)
    have b : j < 0 := by
      exact_mod_cast (by simpa using (div_lt_iff₀ pos).mp (by linarith : (j : ℚ) / s.current.order < 0) : (j : ℚ) < 0)
    omega
  · exact ⟨z, mem, by rw [e]; exact next_on _ _⟩

lemma levels (t : ℕ) :
    (∀ q, onGrid (stage t).current q → padicNorm 2 q ≤ (2 : ℚ) ^ t) ∧
    (∀ z ∈ (stage t).older, ∀ q, onGrid z q → padicNorm 2 q < (2 : ℚ) ^ t) ∧
    (2 ≤ t → ∀ q, onGrid (stage t).current q → padicNorm 2 q = (2 : ℚ) ^ t) := by
  have n2 : padicNorm 2 (2 : ℚ) = 1 / 2 := by simpa using padicNorm.padicNorm_p (p := 2) (by decide)
  induction t with
  | zero =>
    exact ⟨fun q ⟨j, hj⟩ => by simpa [stage, hj] using padicNorm.of_int (p := 2) j,
      by simp [stage], by omega⟩
  | succ t ih =>
    obtain ⟨weak, old, strong⟩ := ih
    have old' : ∀ z ∈ (stage (t + 1)).older, ∀ q, onGrid z q → padicNorm 2 q < (2 : ℚ) ^ (t + 1) := by
      intro z hz q hq
      have su : (2 : ℚ) ^ t < (2 : ℚ) ^ (t + 1) := by rw [pow_succ]; linarith [show (0 : ℚ) < 2 ^ t by positivity]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (weak _ hq).trans_lt su
      · exact (old _ hz _ hq).trans su
    rcases t with _ | t
    · refine ⟨fun q ⟨j, hj⟩ => ?_, old', by omega⟩
      have ph : (stage 1).current.phase = -1 / 2 := by norm_num [stage, step, lastPoint, nextPoint, nextOn]
      rw [hj, ph, show (stage 1).current.order = 2 from rfl]
      refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
      · simpa using frac_norm (-1) 2 (by decide)
      · simpa using frac_norm j 2 (by decide)
    · have ex : ∀ q, onGrid (stage (t + 2)).current q → padicNorm 2 q = (2 : ℚ) ^ (t + 2) := by
        refine fun q h => glevel (by rw [ord]; omega) (by rw [ord]; exact ord_lt _ (by omega)) ?_ h
        cases t with
        | zero =>
          have ph : (stage 2).current.phase = -3 / 4 := by
            norm_num [stage, step, lastPoint, nextPoint, nextOn, min_def]
          have n3 : padicNorm 2 (3 : ℚ) = 1 := (padicNorm.nat_eq_one_iff (p := 2) 3).mpr (by decide)
          rw [ph, show (4 : ℚ) = 2 * 2 by norm_num, padicNorm.div, padicNorm.neg, padicNorm.mul, n3, n2]
          norm_num
        | succ t =>
          let s := stage (t + 2); let l := lastPoint s.current; let u := nextPoint s.current s.older l
          have hl : padicNorm 2 l = (2 : ℚ) ^ (t + 2) := strong (by omega) _ (on_last _)
          obtain ⟨z, hz, hit⟩ := nb_old (t + 1) (by omega)
          have hu : padicNorm 2 u < (2 : ℚ) ^ (t + 2) := old z hz _ hit
          change padicNorm 2 ((l + u) / 2) = _
          rw [padicNorm.div, padicNorm.add_eq_max_of_ne (hl ▸ hu.ne'), hl, max_eq_left hu.le, n2, pow_succ]
          ring
      exact ⟨fun q h => (ex q h).le, old', fun _ => ex⟩

lemma prior_mem (i j : ℕ) (lt : i < j) : (stage i).current ∈ (stage j).older := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self

theorem no_replacement (i j : ℕ) (lt : i < j) (q : ℚ) :
    (onGrid (stage i).current q ∧ onGrid (stage j).current q) ↔ i = 0 ∧ j = 1 ∧ ∃ k : ℤ, q = k := by
  constructor
  · rintro ⟨old, new⟩
    by_cases h : 2 ≤ j
    · linarith [(levels j).2.1 _ (prior_mem i j lt) _ old, (levels j).2.2 h _ new]
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      obtain ⟨k, hk⟩ := old
      exact ⟨rfl, rfl, k, by simpa [stage] using hk⟩
  · rintro ⟨rfl, rfl, k, rfl⟩
    refine ⟨⟨k, by simp [stage]⟩, ⟨2 * k + 1, ?_⟩⟩
    have ph : (stage 1).current.phase = -1 / 2 := by norm_num [stage, step, lastPoint, nextPoint, nextOn]
    rw [ph, ord]; push_cast; ring

end Conjectures.RotatingStars

theorem OMA.solution : type_of% @OMA.S_oeis_a385330.main := Conjectures.RotatingStars.no_replacement
