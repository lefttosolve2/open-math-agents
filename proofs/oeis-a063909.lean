import OMAStatements.S_oeis_a063909
import Mathlib

/-! Proof. If `p` and `2p - 5` are both prime then `p ≥ 5`, and:
* `p % 6 = 5`: `p` is odd, `p ≠ 3`, and `p ≡ 1 (mod 3)` would make `3 ∣ 2p - 5`, forcing
  `2p - 5 = 3`, `p = 4`;
* `p % 7 ≠ 6`: otherwise `7 ∣ 2p - 5`, forcing `p = 6`;
* every residue is a cube mod `p`: with `p = 6k + 5`, `(a ^ (4k + 3)) ^ 3 = a ^ (2(p - 1) + 1) = a`.
Hence every predicate in the twenty equations (after unfolding `occurs`, `mapValues`,
`selectPrimes` and `intersect`) is equivalent to `target`, and the offsets `1 1` and `0 0`
give the same stream. The two indexed equations through `q ↦ (q + 5) / 2` and `k ↦ 6k + 5` also
need the counts below to agree, which follows from the bijections `p ↦ 2p - 5` and
`p ↦ (p - 5) / 6`. -/

namespace OMA.P_a063909
open OMA.S_oeis_a063909

lemma read_one (P : ℕ → Prop) : read P 1 1 = read P 0 0 := by
  funext n x; simp [OMA.S_oeis_a063909.read]

lemma occurs_read (P : ℕ → Prop) (o x : ℕ) : occurs (read P o o) x ↔ P x :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨(below P x).card, h, rfl⟩⟩

lemma occurs_map (f : ℕ → ℕ) (S : Stream) (x : ℕ) :
    occurs (mapValues f S) x ↔ ∃ y, occurs S y ∧ f y = x :=
  ⟨fun ⟨n, y, h, e⟩ => ⟨y, ⟨n, h⟩, e⟩, fun ⟨y, ⟨n, h⟩, e⟩ => ⟨n, y, h, e⟩⟩

lemma tgt_ge {p : ℕ} (h : target p) : 5 ≤ p := by
  obtain ⟨hp, hq⟩ := h
  by_contra hlt
  interval_cases p <;> revert hp hq <;> norm_num

lemma tgt_mod6 {p : ℕ} (h : target p) : p % 6 = 5 := by
  have h5 := tgt_ge h
  obtain ⟨hp, hq⟩ := h
  have h2 : p % 2 = 1 := by
    by_contra hc
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 = 2 := by
    by_contra hc
    rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h0 | h1
    · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
    · have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
  omega

lemma tgt_mod7 {p : ℕ} (h : target p) : p % 7 ≠ 6 := by
  have h5 := tgt_ge h
  obtain ⟨hp, hq⟩ := h
  intro h7
  have := hq.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero (by omega))
  have hp6 : p = 6 := by omega
  rw [hp6] at hp; norm_num at hp

lemma tgt_cube {p : ℕ} (h : target p) (a : ℕ) : ∃ x : ZMod p, x ^ 3 = (a : ZMod p) := by
  have h6 := tgt_mod6 h
  obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
  have hp := h.1
  subst hk
  have := Fact.mk hp
  refine ⟨(a : ZMod (6 * k + 5)) ^ (4 * k + 3), ?_⟩
  rw [← pow_mul]
  by_cases ha : (a : ZMod (6 * k + 5)) = 0
  · rw [ha, zero_pow (by omega)]
  · have h1 := ZMod.pow_card_sub_one_eq_one ha
    rw [show 6 * k + 5 - 1 = 6 * k + 4 by omega] at h1
    rw [show (4 * k + 3) * 3 = (6 * k + 4) + (6 * k + 4) + 1 by ring, pow_succ, pow_add, h1]
    ring

lemma count1 (x : ℕ) (hx : 3 ≤ x) : (below target x).card = (below a145471 (2 * x - 5)).card := by
  unfold below
  refine Finset.card_bij' (fun p _ => 2 * p - 5) (fun q _ => (q + 5) / 2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    have := tgt_ge hp.2
    exact ⟨by omega, hp.2.2, p, by omega, hp.2.1⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    obtain ⟨hqx, hqp, p', hp', hp'p⟩ := hq
    have e : (q + 5) / 2 = p' := by omega
    rw [e]
    exact ⟨by omega, hp'p, by rw [show 2 * p' - 5 = q by omega]; exact hqp⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have := tgt_ge hp.2
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨_, _, p', hp', _⟩ := hq
    omega

lemma count2 (k : ℕ) : (below target (6 * k + 5)).card = (below a145487 k).card := by
  unfold below
  refine Finset.card_bij' (fun p _ => (p - 5) / 6) (fun k' _ => 6 * k' + 5) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    have h6 := tgt_mod6 hp.2
    have e1 : 6 * ((p - 5) / 6) + 5 = p := by omega
    have e2 : 12 * ((p - 5) / 6) + 5 = 2 * p - 5 := by omega
    exact ⟨by omega, by rw [e1]; exact hp.2.1, by rw [e2]; exact hp.2.2⟩
  · intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_range] at hk' ⊢
    exact ⟨by omega, hk'.2.1, by rw [show 2 * (6 * k' + 5) - 5 = 12 * k' + 5 by omega]; exact hk'.2.2⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have h6 := tgt_mod6 hp.2
    omega
  · intro k' _
    omega

lemma A_eq_read (Q : ℕ → Prop) (h : ∀ x, target x ↔ Q x) : A = read Q 0 0 := by
  have : target = Q := funext fun x => propext (h x)
  show read target 1 1 = read Q 0 0
  rw [this, read_one]

theorem result : type_of% @OMA.S_oeis_a063909.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a _ => ?_⟩
  · -- `q ↦ (q + 5) / 2` on A145471
    funext n x
    apply propext
    show (target x ∧ n + 1 = (below target x).card + 1) ↔
      ∃ y, (a145471 y ∧ n + 1 = (below a145471 y).card + 1) ∧ (y + 5) / 2 = x
    constructor
    · rintro ⟨hx, hn⟩
      have := tgt_ge hx
      refine ⟨2 * x - 5, ⟨⟨hx.2, x, by omega, hx.1⟩, ?_⟩, by omega⟩
      rw [hn, count1 x (by omega)]
    · rintro ⟨y, ⟨⟨hy, p, hp, hpp⟩, hn⟩, rfl⟩
      have hyp : (y + 5) / 2 = p := by omega
      rw [hyp]
      have ht : target p := ⟨hpp, by rw [show 2 * p - 5 = y by omega]; exact hy⟩
      refine ⟨ht, ?_⟩
      rw [hn, count1 p (by have := tgt_ge ht; omega), show 2 * p - 5 = y by omega]
  · -- `k ↦ 6k + 5` on A145487
    funext n x
    apply propext
    show (target x ∧ n + 1 = (below target x).card + 1) ↔
      ∃ y, (a145487 y ∧ n + 1 = (below a145487 y).card + 1) ∧ 6 * y + 5 = x
    constructor
    · rintro ⟨hx, hn⟩
      have h6 := tgt_mod6 hx
      have e1 : 6 * ((x - 5) / 6) + 5 = x := by omega
      have e2 : 12 * ((x - 5) / 6) + 5 = 2 * x - 5 := by omega
      refine ⟨(x - 5) / 6, ⟨⟨by rw [e1]; exact hx.1, by rw [e2]; exact hx.2⟩, ?_⟩, e1⟩
      rw [hn, ← count2, e1]
    · rintro ⟨k, ⟨hk, hn⟩, rfl⟩
      refine ⟨⟨hk.1, by rw [show 2 * (6 * k + 5) - 5 = 12 * k + 5 by omega]; exact hk.2⟩, ?_⟩
      rw [hn, count2]
  · -- primes in A089255
    refine A_eq_read _ fun x => ?_
    simp only [oddInput, occurs_read]
    constructor
    · intro hx; have := tgt_mod6 hx; exact ⟨hx.1, by omega, hx.2⟩
    · rintro ⟨hp, _, hq⟩; exact ⟨hp, hq⟩
  · -- primes of the form `u + 2` with `u` in A119681
    refine A_eq_read _ fun x => ?_
    simp only [occurs_map, occurs_read]
    constructor
    · intro hx
      have := tgt_mod6 hx
      have := tgt_ge hx
      exact ⟨hx.1, x - 2, ⟨by omega, by rw [show 2 * (x - 2) - 1 = 2 * x - 5 by omega]; exact hx.2⟩,
        by omega⟩
    · rintro ⟨hp, u, ⟨hu, hq⟩, rfl⟩
      exact ⟨hp, by rw [show 2 * (u + 2) - 5 = 2 * u - 1 by omega]; exact hq⟩
  · -- primes of the form `2k + 3` with `k` in A005098
    refine A_eq_read _ fun x => ?_
    simp only [occurs_map, occurs_read]
    constructor
    · intro hx
      have := tgt_mod6 hx
      have := tgt_ge hx
      refine ⟨hx.1, (x - 3) / 2, ?_, by omega⟩
      show (4 * ((x - 3) / 2) + 1).Prime
      rw [show 4 * ((x - 3) / 2) + 1 = 2 * x - 5 by omega]; exact hx.2
    · rintro ⟨hp, k, hk, rfl⟩
      exact ⟨hp, by rw [show 2 * (2 * k + 3) - 5 = 4 * k + 1 by omega]; exact (hk : (4 * k + 1).Prime)⟩
  · -- primes of the form `(q + 5) / 2` with `q` in A002144
    refine A_eq_read _ fun x => ?_
    simp only [occurs_map, occurs_read]
    constructor
    · intro hx
      have := tgt_mod6 hx
      have := tgt_ge hx
      exact ⟨hx.1, 2 * x - 5, ⟨hx.2, by omega⟩, by omega⟩
    · rintro ⟨hp, q, ⟨hq, hq4⟩, rfl⟩
      exact ⟨hp, by rw [show 2 * ((q + 5) / 2) - 5 = q by omega]; exact hq⟩
  · -- A089255 ∩ A042988
    refine A_eq_read _ fun x => ?_
    simp only [oddInput, occurs_read]
    constructor
    · intro hx
      have := tgt_mod6 hx
      exact ⟨⟨by omega, hx.2⟩, hx.1, tgt_mod7 hx⟩
    · rintro ⟨⟨_, hq⟩, hp, _⟩; exact ⟨hp, hq⟩
  · -- A003627 ∩ A089255
    refine A_eq_read _ fun x => ?_
    simp only [oddInput, occurs_read]
    constructor
    · intro hx
      have := tgt_mod6 hx
      exact ⟨⟨hx.1, by omega⟩, by omega, hx.2⟩
    · rintro ⟨⟨hp, _⟩, _, hq⟩; exact ⟨hp, hq⟩
  · -- A007528 ∩ A089255
    refine A_eq_read _ fun x => ?_
    simp only [oddInput, occurs_read]
    constructor
    · intro hx
      have := tgt_mod6 hx
      exact ⟨⟨hx.1, this⟩, by omega, hx.2⟩
    · rintro ⟨⟨hp, _⟩, _, hq⟩; exact ⟨hp, hq⟩
  · -- primes for which `a` is a cube, ∩ A089255
    refine A_eq_read _ fun x => ?_
    simp only [oddInput, occurs_read]
    constructor
    · intro hx
      have := tgt_mod6 hx
      exact ⟨⟨hx.1, tgt_cube hx a⟩, by omega, hx.2⟩
    · rintro ⟨⟨hp, _⟩, _, hq⟩; exact ⟨hp, hq⟩

end OMA.P_a063909

theorem OMA.solution : type_of% @OMA.S_oeis_a063909.main := OMA.P_a063909.result
