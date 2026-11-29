import OMAStatements.S_oeis_a244474
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Proof of OEIS A244474

Proves Jean-Francois Alcover's conjectured generating function for the 4th-largest distinct value
in row `n` of Stern's diatomic triangle via a closed 7-state Fibonacci automaton on adjacent Stern
pairs starting at row 7, establishing `a (k + 12) = 13 * fib (k + 5) + 34 * fib (k + 6)`.
-/

namespace OMA.A244474

open OMA.S_oeis_a244474 Nat List PowerSeries

private lemma stern_1 : stern 1 = 1 := by rw [stern]

private lemma stern_2m (k : ℕ) : stern (2 * k) = stern k := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, stern]
    simp [show (2 * m + 2) % 2 = 0 by omega, show (2 * m + 2) / 2 = m + 1 by omega]

private lemma stern_2m1 (k : ℕ) : stern (2 * k + 1) = stern k + stern (k + 1) := by
  cases k with
  | zero => rw [show 2 * 0 + 1 = 1 by rfl, stern, stern]
  | succ m =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, stern]
    simp [show (2 * m + 1 + 2) / 2 = m + 1 by omega]

private lemma stern_pow2 : ∀ n, stern (2 ^ n) = 1
  | 0 => stern_1
  | n + 1 => by rw [pow_succ', stern_2m, stern_pow2 n]

private def rp : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | n + 1 => (rp n).flatMap fun p => [(p.1, p.1 + p.2), (p.1 + p.2, p.2)]

private lemma mem_rp_iff (n : ℕ) (p : ℕ × ℕ) :
    p ∈ rp n ↔ ∃ k, 2 ^ n ≤ k ∧ k < 2 ^ (n + 1) ∧ p = (stern k, stern (k + 1)) := by
  induction n generalizing p with
  | zero =>
    have h2 : stern (1 + 1) = 1 := stern_pow2 1
    simp only [rp, mem_singleton]
    constructor
    · rintro rfl; exact ⟨1, by decide, by decide, (Prod.ext stern_1 h2).symm⟩
    · rintro ⟨k, h1, h2', rfl⟩
      have hk : k = 1 := by omega
      subst hk; exact Prod.ext stern_1 h2
  | succ n ih =>
    have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hp2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    simp only [rp, mem_flatMap, mem_cons, not_mem_nil, or_false]
    constructor
    · rintro ⟨q, hq, rfl | rfl⟩ <;> obtain ⟨k, h1, h2, rfl⟩ := (ih q).mp hq
      · exact ⟨2 * k, by omega, by omega, by rw [stern_2m, stern_2m1]⟩
      · exact ⟨2 * k + 1, by omega, by omega, by
          rw [stern_2m1, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, stern_2m]⟩
    · rintro ⟨k, h1, h2, rfl⟩
      rcases even_or_odd' k with ⟨m, rfl | rfl⟩
      · exact ⟨_, (ih _).mpr ⟨m, by omega, by omega, rfl⟩, Or.inl (by rw [stern_2m, stern_2m1])⟩
      · exact ⟨_, (ih _).mpr ⟨m, by omega, by omega, rfl⟩, Or.inr (by
          rw [stern_2m1, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, stern_2m])⟩

private lemma mem_row_iff (n v : ℕ) :
    v ∈ rowValues n ↔ ∃ p ∈ rp n, v = p.1 ∨ v = p.2 := by
  simp only [rowValues, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    by_cases hlt : k < 2 ^ (n + 1)
    · exact ⟨_, (mem_rp_iff n _).mpr ⟨k, h1, hlt, rfl⟩, Or.inl rfl⟩
    · have : 0 < 2 ^ n := Nat.two_pow_pos n; have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      exact ⟨_, (mem_rp_iff n _).mpr ⟨2 ^ n, le_rfl, by omega, rfl⟩,
        Or.inl (by rw [show k = 2 ^ (n + 1) by omega, stern_pow2, stern_pow2])⟩
  · rintro ⟨p, hp, hv⟩
    obtain ⟨k, h1, h2, rfl⟩ := (mem_rp_iff n p).mp hp
    rcases hv with rfl | rfl
    · exact ⟨k, ⟨h1, by omega⟩, rfl⟩
    · exact ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩

private lemma rp_L {n u v : ℕ} (h : (u, v) ∈ rp n) : (u, u + v) ∈ rp (n + 1) := by
  rw [rp]; simp only [mem_flatMap, mem_cons, not_mem_nil, or_false]; exact ⟨_, h, Or.inl rfl⟩

private lemma rp_R {n u v : ℕ} (h : (u, v) ∈ rp n) : (u + v, v) ∈ rp (n + 1) := by
  rw [rp]; simp only [mem_flatMap, mem_cons, not_mem_nil, or_false]; exact ⟨_, h, Or.inr rfl⟩

private def L (c d m : ℕ) : ℕ := c * fib m + d * fib (m + 1)

private lemma L_succ (c d m : ℕ) : L c d (m + 1) = L d (c + d) m := by
  simp only [L, fib_add_two]; ring

private abbrev symEq (u v x y : ℕ) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)

private abbrev Valid (m x : ℕ) : Prop :=
  x ≤ L 13 34 m ∨ x = L 18 31 m ∨ x = L 19 31 m ∨ x = L 21 34 m

private abbrev Safe (m u v : ℕ) : Prop :=
  Valid m u ∧ Valid m v ∧ u ≤ L 21 34 m ∧ v ≤ L 21 34 m ∧
  u + v ≤ L 34 47 m ∧ u + 2 * v ≤ L 47 81 m ∧ 2 * u + v ≤ L 47 81 m

private abbrev Inv (m u v : ℕ) : Prop :=
  Safe m u v ∨
  symEq u v (L 13 21 m) (L 21 34 m) ∨ symEq u v (L 8 13 m) (L 21 34 m) ∨
  symEq u v (L 13 21 m) (L 18 29 m) ∨ symEq u v (L 11 18 m) (L 19 31 m) ∨
  symEq u v (L 12 19 m) (L 19 30 m) ∨ symEq u v (L 12 19 m) (L 19 31 m) ∨
  symEq u v (L 13 18 m) (L 18 31 m)

private lemma fib_32 (m : ℕ) : m = 0 ∨ m = 1 ∨ (3 * fib m ≤ 2 * fib (m + 1) ∧ fib (m + 1) ≤ 2 * fib m) := by
  rcases m with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · right; right
    have h1 := fib_add_two (n := k); have h2 := fib_add_two (n := k + 1)
    have h3 : fib k ≤ fib (k + 1) := fib_mono (by omega)
    rw [show k + 1 + 1 = k + 2 by omega] at h2 ⊢
    rw [show k + 1 + 2 = k + 2 + 1 by omega] at h2
    omega

private lemma inv_valid {m u v : ℕ} (h : Inv m u v) : Valid m u ∧ Valid m v := by
  have hle : fib m ≤ fib (m + 1) := fib_mono (by omega)
  have h32 := fib_32 m
  have mk {a b : ℕ} (ha : Valid m a) (hb : Valid m b) : symEq u v a b → Valid m u ∧ Valid m v :=
    fun | Or.inl ⟨rfl, rfl⟩ => ⟨ha, hb⟩ | Or.inr ⟨rfl, rfl⟩ => ⟨hb, ha⟩
  rcases h with hs | h | h | h | h | h | h | h
  · exact ⟨hs.1, hs.2.1⟩
  · exact mk (Or.inl (by simp only [L]; omega)) (Or.inr (Or.inr (Or.inr rfl))) h
  · exact mk (Or.inl (by simp only [L]; omega)) (Or.inr (Or.inr (Or.inr rfl))) h
  · exact mk (Or.inl (by simp only [L]; omega)) (Or.inl (by simp only [L]; omega)) h
  · exact mk (Or.inl (by simp only [L]; omega)) (Or.inr (Or.inr (Or.inl rfl))) h
  · exact mk (Or.inl (by simp only [L]; omega)) (by
      rcases h32 with rfl | rfl | ⟨h32', _⟩ <;> [decide; decide; exact Or.inl (by simp only [L]; omega)]) h
  · exact mk (Or.inl (by simp only [L]; omega)) (Or.inr (Or.inr (Or.inl rfl))) h
  · exact mk (Or.inl (by simp only [L]; omega)) (Or.inr (Or.inl rfl)) h

private lemma inv_stepL {m u v : ℕ} (h : Inv m u v) : Inv (m + 1) u (u + v) := by
  have hle : fib m ≤ fib (m + 1) := fib_mono (by omega)
  have h32 := fib_32 m
  rcases h with ⟨_, _, hu, hv, huv, hu2v, h2uv⟩ | h | h | h | h | h | h | h
  · left; refine ⟨Or.inl ?_, Or.inl ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [L, fib_add_two] at * <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; left; left; simp only [L, fib_add_two]; constructor <;> omega
    · right; left; left; simp only [L, fib_add_two]; constructor <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨Or.inl ?_, Or.inl ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [L, fib_add_two] <;> omega
    · right; right; right; left; left; simp only [L, fib_add_two]; constructor <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inl ?_)), ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [L, fib_add_two] <;> omega
    · right; right; right; right; left; left; simp only [L, fib_add_two]; constructor <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h32 with rfl | rfl | ⟨_, h21⟩
      · left; decide
      · left; decide
      · left; refine ⟨Or.inl ?_, Or.inl ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [L, fib_add_two] <;> omega
    · right; right; right; right; right; left; left; simp only [L, fib_add_two]; constructor <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [L, fib_add_two] <;> omega
    · rcases h32 with rfl | rfl | ⟨h32', _⟩
      · left; decide
      · right; right; right; right; right; right; right; left; decide
      · left; refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [L, fib_add_two] <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inl ?_)), ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [L, fib_add_two] <;> omega
    · right; right; right; right; right; right; left; left; simp only [L, fib_add_two]; constructor <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [L, fib_add_two] <;> omega
    · right; right; right; right; right; right; right; left; simp only [L, fib_add_two]; constructor <;> omega

private lemma inv_sym {m u v : ℕ} (h : Inv m u v) : Inv m v u := by
  have hs {x y : ℕ} : symEq u v x y → symEq v u x y
    | Or.inl ⟨a, b⟩ => Or.inr ⟨b, a⟩
    | Or.inr ⟨a, b⟩ => Or.inl ⟨b, a⟩
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | h | h | h | h | h | h | h
  · exact Or.inl ⟨h2, h1, h4, h3, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl (hs h))
  · exact Or.inr (Or.inr (Or.inl (hs h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hs h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hs h)))))))

private lemma rp_inv (m : ℕ) : ∀ p ∈ rp (m + 7), Inv m p.1 p.2 := by
  induction m with
  | zero =>
    have hb : (rp 7).all (fun p => decide (Inv 0 p.1 p.2)) = true := by decide
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp hb p hp)
  | succ m ih =>
    intro p hp
    rw [show m + 1 + 7 = (m + 7) + 1 by omega, rp] at hp
    simp only [mem_flatMap, mem_cons, not_mem_nil, or_false] at hp
    rcases hp with ⟨q, hq, rfl | rfl⟩
    · exact inv_stepL (ih q hq)
    · exact inv_sym (by simpa [add_comm] using inv_stepL (inv_sym (ih q hq)))

private lemma row_valid (m x : ℕ) (hx : x ∈ rowValues (m + 7)) : Valid m x := by
  obtain ⟨p, hp, rfl | rfl⟩ := (mem_row_iff _ _).mp hx
  · exact (inv_valid (rp_inv m p hp)).1
  · exact (inv_valid (rp_inv m p hp)).2

private lemma has_chain {n c d : ℕ}
    (h0 : (L c d 0, L d (c + d) 0) ∈ rp n ∨ (L d (c + d) 0, L c d 0) ∈ rp n) :
    ∀ k, (L c d k, L d (c + d) k) ∈ rp (k + n) ∨ (L d (c + d) k, L c d k) ∈ rp (k + n)
  | 0 => by simpa using h0
  | k + 1 => by
    have heq : L c d k + L d (c + d) k = L d (c + d) (k + 1) := by simp only [L, fib_add_two]; ring
    have heq' : L d (c + d) k = L c d (k + 1) := (L_succ c d k).symm
    rw [show k + 1 + n = (k + n) + 1 by omega]
    rcases has_chain h0 k with h | h
    · right; have := rp_R h; rwa [heq, heq'] at this
    · left; have := rp_L h; rwa [add_comm (L d (c + d) k), heq, heq'] at this

private lemma mem_row_chain {n c d : ℕ}
    (h0 : (L c d 0, L d (c + d) 0) ∈ rp n ∨ (L d (c + d) 0, L c d 0) ∈ rp n) (k : ℕ) :
    L d (c + d) k ∈ rowValues (k + n) := by
  rw [mem_row_iff]
  rcases has_chain h0 k with h | h
  · exact ⟨_, h, Or.inr rfl⟩
  · exact ⟨_, h, Or.inl rfl⟩

private lemma peel_max {L : List ℕ} (hp : L.Pairwise (· > ·)) {v : ℕ} (hv : v ∈ L)
    (hmax : ∀ x ∈ L, x ≤ v) :
    ∃ L', L = v :: L' ∧ L'.Pairwise (· > ·) ∧ ∀ x, x ∈ L' ↔ x ∈ L ∧ x ≠ v := by
  cases L with
  | nil => simp at hv
  | cons x t =>
    rw [pairwise_cons] at hp
    have hx : x = v := by
      rcases mem_cons.mp hv with rfl | ht
      · rfl
      · have := hp.1 v ht; have := hmax x mem_cons_self; omega
    subst x
    exact ⟨t, rfl, hp.2, fun y => ⟨fun hy => ⟨mem_cons_of_mem _ hy, fun h => by have := hp.1 y hy; omega⟩,
      fun ⟨hy, hne⟩ => (mem_cons.mp hy).resolve_left hne⟩⟩

private lemma sort_getD3 {s : Finset ℕ} {v1 v2 v3 v4 : ℕ}
    (h1 : v1 ∈ s) (h2 : v2 ∈ s) (h3 : v3 ∈ s) (h4 : v4 ∈ s)
    (h43 : v4 < v3) (h32 : v3 < v2) (h21 : v2 < v1)
    (hub : ∀ x ∈ s, x ≤ v4 ∨ x = v3 ∨ x = v2 ∨ x = v1) :
    ((s.sort (· ≤ ·)).reverse).getD 3 0 = v4 := by
  have hlt : ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·) := by
    intro L; induction L with
    | nil => intros; exact Pairwise.nil
    | cons x t ih =>
      intro h1 h2; rw [pairwise_cons] at h1 ⊢; rw [nodup_cons] at h2
      exact ⟨fun y hy => lt_of_le_of_ne (h1.1 y hy) fun h => h2.1 (h ▸ hy), ih h1.2 h2.2⟩
  have hp0 := pairwise_reverse.mpr (hlt (Finset.pairwise_sort s (· ≤ ·)) (Finset.sort_nodup s (· ≤ ·)))
  have hm0 : ∀ x, x ∈ (s.sort (· ≤ ·)).reverse ↔ x ∈ s := fun x => by rw [mem_reverse, Finset.mem_sort]
  obtain ⟨L1, e1, hp1, hm1⟩ := peel_max hp0 ((hm0 _).mpr h1) fun x hx => by have := hub x ((hm0 _).mp hx); omega
  obtain ⟨L2, e2, hp2, hm2⟩ := peel_max hp1 ((hm1 _).mpr ⟨(hm0 _).mpr h2, by omega⟩) fun x hx => by
    obtain ⟨hx0, _⟩ := (hm1 x).mp hx; have := hub x ((hm0 _).mp hx0); omega
  obtain ⟨L3, e3, hp3, hm3⟩ := peel_max hp2 ((hm2 _).mpr ⟨(hm1 _).mpr ⟨(hm0 _).mpr h3, by omega⟩, by omega⟩) fun x hx => by
    obtain ⟨hx1, _⟩ := (hm2 x).mp hx; obtain ⟨hx0, _⟩ := (hm1 x).mp hx1; have := hub x ((hm0 _).mp hx0); omega
  obtain ⟨L4, e4, _, _⟩ := peel_max hp3 ((hm3 _).mpr ⟨(hm2 _).mpr ⟨(hm1 _).mpr ⟨(hm0 _).mpr h4, by omega⟩, by omega⟩, by omega⟩) fun x hx => by
    obtain ⟨hx2, _⟩ := (hm3 x).mp hx; obtain ⟨hx1, _⟩ := (hm2 x).mp hx2
    obtain ⟨hx0, _⟩ := (hm1 x).mp hx1; have := hub x ((hm0 _).mp hx0); omega
  rw [e1, e2, e3, e4]; rfl

private lemma a_sm {n v1 v2 v3 v4 : ℕ}
    (hc : v4 < v3 ∧ v3 < v2 ∧ v2 < v1 ∧
      ([v1, v2, v3, v4].all fun v => (rp n).any fun p => p.1 == v || p.2 == v) = true ∧
      ((rp n).all fun p => decide ((p.1 ≤ v4 ∨ p.1 = v3 ∨ p.1 = v2 ∨ p.1 = v1) ∧
        (p.2 ≤ v4 ∨ p.2 = v3 ∨ p.2 = v2 ∨ p.2 = v1))) = true) : a n = v4 := by
  rcases hc with ⟨h43, h32, h21, hm, hub⟩
  have hm' : ∀ v ∈ [v1, v2, v3, v4], v ∈ rowValues n := fun v hv => by
    obtain ⟨p, hp, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hm v hv)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact (mem_row_iff n v).mpr ⟨p, hp, h.imp Eq.symm Eq.symm⟩
  apply sort_getD3 (hm' v1 (by simp)) (hm' v2 (by simp)) (hm' v3 (by simp)) (hm' v4 (by simp)) h43 h32 h21
  intro x hx; obtain ⟨p, hp, rfl | rfl⟩ := (mem_row_iff n x).mp hx
  · exact (of_decide_eq_true (List.all_eq_true.mp hub p hp)).1
  · exact (of_decide_eq_true (List.all_eq_true.mp hub p hp)).2

private lemma chains (k : ℕ) :
    L 34 55 k ∈ rowValues (k + 8) ∧ L 31 50 k ∈ rowValues (k + 8) ∧
    L 31 49 k ∈ rowValues (k + 8) ∧ L 34 47 k ∈ rowValues (k + 8) :=
  ⟨mem_row_chain (n := 8) (c := 21) (d := 34) (Or.inr (rp_R (by decide : (21, 34) ∈ rp 7))) k,
   mem_row_chain (n := 8) (c := 19) (d := 31) (Or.inr (rp_R (by decide : (19, 31) ∈ rp 7))) k,
   mem_row_chain (n := 8) (c := 18) (d := 31) (Or.inr (rp_R (by decide : (18, 31) ∈ rp 7))) k,
   mem_row_chain (n := 8) (c := 13) (d := 34) (Or.inl (rp_L (by decide : (34, 13) ∈ rp 7))) k⟩

private lemma a_ge12 (k : ℕ) : a (k + 12) = L 13 34 (k + 5) := by
  have hch := chains (k + 4)
  rw [show k + 4 + 8 = k + 12 by omega,
      show L 34 55 (k + 4) = L 21 34 (k + 5) from (L_succ 21 34 (k + 4)).symm,
      show L 31 50 (k + 4) = L 19 31 (k + 5) from (L_succ 19 31 (k + 4)).symm,
      show L 31 49 (k + 4) = L 18 31 (k + 5) from (L_succ 18 31 (k + 4)).symm,
      show L 34 47 (k + 4) = L 13 34 (k + 5) from (L_succ 13 34 (k + 4)).symm] at hch
  have hlt : L 13 34 (k + 5) < L 18 31 (k + 5) ∧ L 18 31 (k + 5) < L 19 31 (k + 5) ∧
      L 19 31 (k + 5) < L 21 34 (k + 5) := by
    have f2 := fib_add_two (n := k)
    have f3 : fib (k + 3) = fib (k + 1) + fib (k + 2) := by rw [show k + 3 = (k + 1) + 2 by omega, fib_add_two]
    have f4 : fib (k + 4) = fib (k + 2) + fib (k + 3) := by rw [show k + 4 = (k + 2) + 2 by omega, fib_add_two]
    have f5 : fib (k + 5) = fib (k + 3) + fib (k + 4) := by rw [show k + 5 = (k + 3) + 2 by omega, fib_add_two]
    have f6 : fib (k + 5 + 1) = fib (k + 4) + fib (k + 5) := by rw [show k + 5 + 1 = (k + 4) + 2 by omega, fib_add_two]
    have hp : 0 < fib (k + 1) := fib_pos.mpr (by omega)
    simp only [L]; refine ⟨?_, ?_, ?_⟩ <;> omega
  exact sort_getD3 hch.1 hch.2.1 hch.2.2.1 hch.2.2.2 hlt.1 hlt.2.1 hlt.2.2
    fun x hx => row_valid (k + 5) x hx

private lemma a_mid8 {k v4 : ℕ} (h4 : v4 ∈ rowValues (k + 8))
    (hc : v4 < L 31 49 k ∧ L 31 49 k < L 31 50 k ∧ L 31 50 k < L 34 55 k ∧
      (L 34 47 k ≤ v4 ∨ (L 34 47 k = L 31 49 k ∧ L 31 49 k = v4 + 1) ∨
        (L 34 47 k = L 31 50 k ∧ L 31 49 k = v4 + 1 ∧ L 31 50 k = v4 + 2))) :
    a (k + 8) = v4 := by
  have hch := chains k
  apply sort_getD3 hch.1 hch.2.1 hch.2.2.1 h4 hc.1 hc.2.1 hc.2.2.1
  intro x hx
  have hv := row_valid (k + 1) x hx
  unfold Valid at hv
  rw [L_succ, L_succ, L_succ, L_succ] at hv
  simp only [Nat.reduceAdd] at hv
  omega

private lemma a_vals :
    a 3 = 2 ∧ a 4 = 4 ∧ a 5 = 10 ∧ a 6 = 17 ∧ a 7 = 29 ∧ a 8 = 47 ∧
    a 9 = 79 ∧ a 10 = 128 ∧ a 11 = 208 ∧ a 12 = 337 ∧ a 13 = 546 :=
  ⟨a_sm (n:=3) (v1:=5) (v2:=4) (v3:=3) (v4:=2) (by decide),
   a_sm (n:=4) (v1:=8) (v2:=7) (v3:=5) (v4:=4) (by decide),
   a_sm (n:=5) (v1:=13) (v2:=12) (v3:=11) (v4:=10) (by decide),
   a_sm (n:=6) (v1:=21) (v2:=19) (v3:=18) (v4:=17) (by decide),
   a_sm (n:=7) (v1:=34) (v2:=31) (v3:=30) (v4:=29) (by decide),
   a_mid8 (k:=0) (by simpa [show L 34 47 0 = 47 by decide] using (chains 0).2.2.2) (by decide),
   a_mid8 (k:=1) ((mem_row_iff 9 79).mpr ⟨_, rp_L (rp_L (by decide : (30, 19) ∈ rp 7)), Or.inr rfl⟩) (by decide),
   a_mid8 (k:=2) (by simpa [show L 34 47 2 = 128 by decide] using (chains 2).2.2.2) (by decide),
   a_mid8 (k:=3) ((mem_row_iff 11 208).mpr ⟨_, rp_L (rp_R (rp_L (rp_R (by decide : (21, 29) ∈ rp 7)))), Or.inr rfl⟩) (by decide),
   by rw [show (12 : ℕ) = 0 + 12 by rfl, a_ge12]; decide,
   by rw [show (13 : ℕ) = 1 + 12 by rfl, a_ge12]; decide⟩

private lemma a_rec (k : ℕ) : a (k + 14) = a (k + 13) + a (k + 12) := by
  rw [show k + 14 = (k + 2) + 12 by omega, show k + 13 = (k + 1) + 12 by omega,
      a_ge12, a_ge12, a_ge12]
  simp only [L, show k + 2 + 5 = (k + 5) + 2 by omega, show k + 1 + 5 = k + 5 + 1 by omega, fib_add_two]
  ring

end OMA.A244474

open PowerSeries OMA.S_oeis_a244474 OMA.A244474 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244474.main := by
  ext k
  have hmul : (PowerSeries.mk fun k => (a (k + 3) : ℚ)) * (-1 + X + X ^ 2) =
      -(PowerSeries.mk fun k => (a (k + 3) : ℚ)) +
      (PowerSeries.mk fun k => (a (k + 3) : ℚ)) * X ^ 1 +
      (PowerSeries.mk fun k => (a (k + 3) : ℚ)) * X ^ 2 := by ring
  have hrhs : (-2 - 2 * X - 4 * X ^ 2 - 3 * X ^ 3 - 2 * X ^ 4 - X ^ 5 -
      3 * X ^ 6 - 2 * X ^ 7 - X ^ 8 - X ^ 9 - X ^ 10 : PowerSeries ℚ) =
      -(C 2) - C 2 * X ^ 1 - C 4 * X ^ 2 - C 3 * X ^ 3 - C 2 * X ^ 4 - X ^ 5 -
      C 3 * X ^ 6 - C 2 * X ^ 7 - X ^ 8 - X ^ 9 - X ^ 10 := by simp only [map_ofNat, pow_one]
  rw [hmul, hrhs]
  simp only [map_add, map_sub, map_neg, coeff_mk, coeff_mul_X_pow', coeff_C, coeff_X_pow]
  obtain ⟨v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := a_vals
  by_cases hk : k ≤ 10
  · interval_cases k <;> simp [v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 11 ≤ k by omega)
    have hrec := a_rec m
    simp only [if_pos (by omega : 1 ≤ 11 + m), if_pos (by omega : 2 ≤ 11 + m),
      if_neg (by omega : ¬ 11 + m = 0), if_neg (by omega : ¬ 11 + m = 5),
      if_neg (by omega : ¬ 11 + m = 8), if_neg (by omega : ¬ 11 + m = 9),
      if_neg (by omega : ¬ 11 + m = 10),
      if_pos (by omega : 3 ≤ 11 + m), if_pos (by omega : 4 ≤ 11 + m),
      if_pos (by omega : 6 ≤ 11 + m), if_pos (by omega : 7 ≤ 11 + m),
      if_neg (by omega : ¬ 11 + m - 1 = 0), if_neg (by omega : ¬ 11 + m - 2 = 0),
      if_neg (by omega : ¬ 11 + m - 3 = 0), if_neg (by omega : ¬ 11 + m - 4 = 0),
      if_neg (by omega : ¬ 11 + m - 6 = 0), if_neg (by omega : ¬ 11 + m - 7 = 0)]
    rw [show 11 + m + 3 = m + 14 by omega, show 11 + m - 1 + 3 = m + 13 by omega,
        show 11 + m - 2 + 3 = m + 12 by omega, hrec]
    push_cast; ring

