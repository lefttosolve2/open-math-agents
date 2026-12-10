import OMAReductions.R_oeis_a271620_R1
import Mathlib

open OMA.S_oeis_a271620

namespace OMA.P_oeis_a271620_R1_H1

def Zd (d : ℕ) : Prop := Even (padicValNat 2 d)

theorem zd_double {e : ℕ} (he : e ≠ 0) : padicValNat 2 (2 * e) = padicValNat 2 e + 1 := by
  rw [padicValNat.mul (by norm_num) he, padicValNat.self (by norm_num)]
  omega

theorem zd_contra {e : ℕ} (h2 : Zd (2 * e)) (h1 : Zd e) (he : e ≠ 0) : False := by
  unfold Zd at h1 h2
  rw [zd_double he, Nat.even_add_one] at h2
  exact h2 h1

theorem zd_congr {x y : ℕ} (h : Zd x) (e : x = y) : Zd y := e ▸ h

theorem zd_split {d : ℕ} (h : ¬ Zd d) : ∃ u, d = 2 * u ∧ u ≠ 0 ∧ Zd u := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact h (by simp [Zd])
  have hv : 1 ≤ padicValNat 2 d := by
    by_contra hc
    exact h (by unfold Zd; rw [show padicValNat 2 d = 0 by omega]; exact ⟨0, rfl⟩)
  have hdvd : 2 ∣ d := dvd_of_one_le_padicValNat hv
  obtain ⟨u, rfl⟩ := hdvd
  have hu : u ≠ 0 := by rintro rfl; simp at hd
  refine ⟨u, rfl, hu, ?_⟩
  unfold Zd at h ⊢
  rw [zd_double hu, Nat.even_add_one] at h
  exact not_not.mp h

def Zc (p : Position) : Prop :=
  (p 0 = p 1 ∧ Zd (p 2 - p 0 + (p 0 - p 2))) ∨
  (p 0 = p 2 ∧ Zd (p 1 - p 0 + (p 0 - p 1))) ∨
  (p 1 = p 2 ∧ Zd (p 0 - p 1 + (p 1 - p 0)))

def Zs (p : Position) : Prop :=
  ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ p i = p j ∧ Zd (p l - p i + (p i - p l))

theorem zs_zc {p : Position} (h : Zs p) : Zc p := by
  obtain ⟨i, j, l, hij, hil, hjl, he, hz⟩ := h
  unfold Zc
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [ne_eq, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one] at hij hil hjl he hz ⊢ <;>
    first
    | exact absurd trivial hij
    | exact absurd trivial hil
    | exact absurd trivial hjl
    | exact Or.inl ⟨by omega, zd_congr hz (by omega)⟩
    | exact Or.inr (Or.inl ⟨by omega, zd_congr hz (by omega)⟩)
    | exact Or.inr (Or.inr ⟨by omega, zd_congr hz (by omega)⟩)

theorem move_values {p q : Position} (h : IsMove p q) :
    ∃ k, 0 < k ∧
      ((p 1 + 2 * k ≤ p 0 ∧ q 0 = p 0 - k ∧ q 1 = p 1 + k ∧ q 2 = p 2) ∨
       (p 2 + 2 * k ≤ p 0 ∧ q 0 = p 0 - k ∧ q 2 = p 2 + k ∧ q 1 = p 1) ∨
       (p 0 + 2 * k ≤ p 1 ∧ q 1 = p 1 - k ∧ q 0 = p 0 + k ∧ q 2 = p 2) ∨
       (p 2 + 2 * k ≤ p 1 ∧ q 1 = p 1 - k ∧ q 2 = p 2 + k ∧ q 0 = p 0) ∨
       (p 0 + 2 * k ≤ p 2 ∧ q 2 = p 2 - k ∧ q 0 = p 0 + k ∧ q 1 = p 1) ∨
       (p 1 + 2 * k ≤ p 2 ∧ q 2 = p 2 - k ∧ q 1 = p 1 + k ∧ q 0 = p 0)) := by
  obtain ⟨i, j, hij, k, hk, hb, hi, hj, hl⟩ := h
  refine ⟨k, hk, ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl ⟨hb, hi, hj, hl 2 (by decide) (by decide)⟩
  · exact Or.inr (Or.inl ⟨hb, hi, hj, hl 1 (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hb, hi, hj, hl 2 (by decide) (by decide)⟩))
  · exact absurd rfl hij
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hi, hj, hl 0 (by decide) (by decide)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hi, hj, hl 1 (by decide) (by decide)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, hi, hj, hl 0 (by decide) (by decide)⟩))))
  · exact absurd rfl hij

theorem energy_lt {p q : Position} (h : IsMove p q) :
    q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  obtain ⟨k, hk, hc⟩ := move_values h
  have key : ∀ x y k : ℕ, 0 < k → y + 2 * k ≤ x → (x - k) ^ 2 + (y + k) ^ 2 < x ^ 2 + y ^ 2 := by
    intro x y k hk hxy
    obtain ⟨z, rfl⟩ : ∃ z, x = z + k := ⟨x - k, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  rcases hc with ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ |
      ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> have := key _ _ k hk b <;> omega

theorem no_zero_to_zero {p q : Position} (h : IsMove p q) (hp : Zc p) (hq : Zc q) : False := by
  obtain ⟨k, hk, hc⟩ := move_values h
  unfold Zc at hp hq
  rcases hp with ⟨e1, z1⟩ | ⟨e1, z1⟩ | ⟨e1, z1⟩ <;>
  rcases hq with ⟨e2, z2⟩ | ⟨e2, z2⟩ | ⟨e2, z2⟩ <;>
  rcases hc with ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ |
      ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ <;>
  first
  | omega
  | exact zd_contra (zd_congr z1 (by omega)) z2 (by omega)

def mv (p : Position) (i j : Fin 3) (k : ℕ) : Position :=
  fun l => if l = i then p i - k else if l = j then p j + k else p l

theorem mv_move {p : Position} {i j : Fin 3} {k : ℕ} (hij : i ≠ j) (hk : 0 < k)
    (hb : p j + 2 * k ≤ p i) : IsMove p (mv p i j k) := by
  refine ⟨i, j, hij, k, hk, hb, by simp [mv], by simp [mv, Ne.symm hij], ?_⟩
  intro l hli hlj
  simp [mv, hli, hlj]

theorem mv_i (p : Position) (i j : Fin 3) (k : ℕ) : mv p i j k i = p i - k := by simp [mv]

theorem mv_j (p : Position) {i j : Fin 3} (k : ℕ) (hij : i ≠ j) : mv p i j k j = p j + k := by
  simp [mv, Ne.symm hij]

theorem mv_l (p : Position) {i j l : Fin 3} (k : ℕ) (hli : l ≠ i) (hlj : l ≠ j) :
    mv p i j k l = p l := by simp [mv, hli, hlj]

theorem sorted_move (p : Position) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : p x ≤ p y) (h2 : p y ≤ p z) (hn : ¬ Zs p) : ∃ q, IsMove p q ∧ Zs q := by
  have hyx := Ne.symm hxy
  have hzx := Ne.symm hxz
  have hzy := Ne.symm hyz
  by_cases hs : p x = p y
  · have hz : ¬ Zd (p z - p x + (p x - p z)) := fun hz => hn ⟨x, y, z, hxy, hxz, hyz, hs, hz⟩
    obtain ⟨u, hu, hu0, hzu⟩ := zd_split hz
    refine ⟨mv p z y u, mv_move hzy (by omega) (by omega), y, z, x, hyz, hyx, hzx, ?_, ?_⟩
    · rw [mv_i, mv_j _ _ hzy]; omega
    · refine zd_congr hzu ?_
      rw [mv_j _ _ hzy, mv_l _ _ hxz hxy]; omega
  by_cases ht : p y = p z
  · have hz : ¬ Zd (p x - p y + (p y - p x)) := fun hz => hn ⟨y, z, x, hyz, hyx, hzx, ht, hz⟩
    obtain ⟨u, hu, hu0, hzu⟩ := zd_split hz
    refine ⟨mv p y x u, mv_move hyx (by omega) (by omega), x, y, z, hxy, hxz, hyz, ?_, ?_⟩
    · rw [mv_i, mv_j _ _ hyx]; omega
    · refine zd_congr hzu ?_
      rw [mv_j _ _ hyx, mv_l _ _ hzy hzx]; omega
  by_cases hd : Zd ((p z - p y) - (p y - p x) + ((p y - p x) - (p z - p y)))
  · by_cases hst : p y - p x ≤ p z - p y
    · refine ⟨mv p z x (p y - p x), mv_move hzx (by omega) (by omega), x, y, z, hxy, hxz, hyz,
        ?_, ?_⟩
      · rw [mv_j _ _ hzx, mv_l _ _ hyz hyx]; omega
      · refine zd_congr hd ?_
        rw [mv_j _ _ hzx, mv_i]; omega
    · refine ⟨mv p z x (p z - p y), mv_move hzx (by omega) (by omega), y, z, x, hyz, hyx, hzx,
        ?_, ?_⟩
      · rw [mv_i, mv_l _ _ hyz hyx]; omega
      · refine zd_congr hd ?_
        rw [mv_j _ _ hzx, mv_l _ _ hyz hyx]; omega
  · obtain ⟨u, hu, hu0, hzu⟩ := zd_split hd
    by_cases hst : p y - p x ≤ p z - p y
    · refine ⟨mv p z x (p y - p x + u), mv_move hzx (by omega) (by omega), x, z, y, hxz, hxy,
        hzy, ?_, ?_⟩
      · rw [mv_i, mv_j _ _ hzx]; omega
      · refine zd_congr hzu ?_
        rw [mv_j _ _ hzx, mv_l _ _ hyz hyx]; omega
    · refine ⟨mv p z x (p z - p y + u), mv_move hzx (by omega) (by omega), x, z, y, hxz, hxy,
        hzy, ?_, ?_⟩
      · rw [mv_i, mv_j _ _ hzx]; omega
      · refine zd_congr hzu ?_
        rw [mv_j _ _ hzx, mv_l _ _ hyz hyx]; omega

theorem exists_zero_move {p : Position} (hn : ¬ Zc p) : ∃ q, IsMove p q ∧ Zc q := by
  have hs : ¬ Zs p := fun h => hn (zs_zc h)
  have key : ∃ q, IsMove p q ∧ Zs q := by
    rcases le_total (p 0) (p 1) with a | a <;> rcases le_total (p 1) (p 2) with b | b <;>
      rcases le_total (p 0) (p 2) with c | c
    all_goals first
      | exact sorted_move p (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide) (by omega) (by omega) hs
      | exact sorted_move p (x := 0) (y := 2) (z := 1) (by decide) (by decide) (by decide) (by omega) (by omega) hs
      | exact sorted_move p (x := 1) (y := 0) (z := 2) (by decide) (by decide) (by decide) (by omega) (by omega) hs
      | exact sorted_move p (x := 1) (y := 2) (z := 0) (by decide) (by decide) (by decide) (by omega) (by omega) hs
      | exact sorted_move p (x := 2) (y := 0) (z := 1) (by decide) (by decide) (by decide) (by omega) (by omega) hs
      | exact sorted_move p (x := 2) (y := 1) (z := 0) (by decide) (by decide) (by decide) (by omega) (by omega) hs
  obtain ⟨q, hm, hq⟩ := key
  exact ⟨q, hm, zs_zc hq⟩

theorem zero_iff (g : Position → ℕ) (hg : IsGrundy g) :
    ∀ n : ℕ, ∀ p : Position, p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = n → (g p = 0 ↔ Zc p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    have ihq : ∀ q, IsMove p q → (g q = 0 ↔ Zc q) := fun q hm =>
      ih _ (hp ▸ energy_lt hm) q rfl
    constructor
    · intro h0
      by_contra hn
      obtain ⟨q, hm, hq⟩ := exists_zero_move hn
      have := (hg p).1 q hm
      rw [h0] at this
      exact this ((ihq q hm).2 hq)
    · intro hz
      have hmem : (0 : ℕ) ∈ {m : ℕ | ∀ q : Position, IsMove p q → g q ≠ m} := by
        intro q hm h0
        exact no_zero_to_zero hm hz ((ihq q hm).1 h0)
      have := (hg p).2 hmem
      omega

theorem zd_value (k j : ℕ) : Zd (2 ^ (2 * k) * (2 * j + 1)) := by
  unfold Zd
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  exact ⟨k, by ring⟩

end OMA.P_oeis_a271620_R1_H1

open OMA.P_oeis_a271620_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a271620_R1.H1 := by
  intro g hg k j
  refine (zero_iff g hg _ _ rfl).2 (Or.inl ⟨rfl, ?_⟩)
  refine zd_congr (zd_value k j) ?_
  simp
