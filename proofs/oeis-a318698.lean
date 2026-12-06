import OMAStatements.S_oeis_a318698
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

namespace OMA.P_oeis_a318698
open OMA.S_oeis_a318698

private lemma sd (v : ℕ) : ∃ d, d ∈ digits v := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [digits, hv]⟩
  · cases h : Nat.digits 10 v with
    | nil => exact (hv (Nat.digits_eq_nil_iff_eq_zero.mp h)).elim
    | cons d _ => exact ⟨d, by simp [digits, hv, h]⟩

private lemma dlt {v d : ℕ} (h : d ∈ digits v) : d < 10 := by
  by_cases hv : v = 0
  · have : d = 0 := by simpa [digits, hv] using h
    omega
  · exact Nat.digits_lt_base (b := 10) (by omega) (by simpa only [digits, if_neg hv] using h)

private lemma ls {d e r : ℕ} (hd : d < 10) (he : e < 10) (hr : r < 2) (t : ℕ) :
    ∃ x > t, x % 2 = r ∧ d ∈ digits x ∧ e ∈ digits x := by
  let x := r + 10 * (e + 10 * (d + 10 * (t + 1)))
  have hx : digits x = r :: e :: d :: Nat.digits 10 (t + 1) := by
    unfold digits
    rw [if_neg (by dsimp [x]; omega)]
    dsimp only [x]
    rw [Nat.digits_add 10 (by omega) r _ (by omega) (Or.inr (by omega)),
        Nat.digits_add 10 (by omega) e _ he (Or.inr (by omega)),
        Nat.digits_add 10 (by omega) d _ hd (Or.inr (by omega))]
  refine ⟨x, by dsimp [x]; omega, by dsimp [x]; omega, ?_, ?_⟩ <;> simp [hx]

private lemma ee (s : Finset ℕ) (v p : ℕ) : ∃ x, eligible s v p x := by
  obtain ⟨d, hd⟩ := sd v
  obtain ⟨x, hx, hp, hxd, _⟩ := ls (dlt hd) (e := 0) (r := p % 2) (by omega) (by omega) (s.sup id)
  exact ⟨x, fun h => (not_le_of_gt hx) (Finset.le_sup (f := id) h), hp, ⟨d, hd, hxd⟩⟩

private lemma vs (s n : ℕ) : a s (n + 1) = next (state s n).2 (a s n) (n + 1 + s) := by
  cases h : state s n with | mk _ _ => simp only [a, state, h]
private lemma ss (s n : ℕ) : (state s (n + 1)).2 = insert (a s (n + 1)) (state s n).2 := by
  cases h : state s n with | mk _ _ => simp only [a, state, h]

private lemma se (s n : ℕ) : eligible (state s n).2 (a s n) (n + 1 + s) (a s (n + 1)) := by
  classical
  have h := ee (state s n).2 (a s n) (n + 1 + s)
  rw [vs, next, dif_pos h]
  exact Nat.find_spec h

private lemma sl {s n m : ℕ} (hm : eligible (state s n).2 (a s n) (n + 1 + s) m) : a s (n + 1) ≤ m := by
  classical
  have h : ∃ x, eligible (state s n).2 (a s n) (n + 1 + s) x := ⟨m, hm⟩
  rw [vs, next, dif_pos h]
  exact Nat.find_min' h hm

private lemma siff (s n x : ℕ) : x ∈ (state s n).2 ↔ ∃ i ≤ n, a s i = x := by
  induction n with
  | zero =>
    change x ∈ ({s} : Finset ℕ) ↔ ∃ i ≤ 0, a s i = x
    rw [Finset.mem_singleton]
    exact ⟨fun h => ⟨0, le_rfl, h.symm⟩, fun ⟨i, hi, h⟩ => (Nat.le_zero.mp hi ▸ h).symm⟩
  | succ n ih =>
    rw [ss, Finset.mem_insert, ih]
    exact ⟨by rintro (h | ⟨i, hi, h⟩); exacts [⟨n + 1, le_rfl, h.symm⟩, ⟨i, by omega, h⟩],
      by rintro ⟨i, hi, h⟩; rcases eq_or_lt_of_le hi with rfl | hi; exacts [Or.inl h.symm, Or.inr ⟨i, by omega, h⟩]⟩

private lemma vp (s n : ℕ) : a s n % 2 = (n + s) % 2 := by
  cases n with | zero => simp [a, state] | succ n => exact (se s n).2.1

private lemma vinj (s : ℕ) : Function.Injective (a s) := by
  intro i j h
  by_contra hn
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hn) (by omega)
  rcases j with _ | n; · omega
  exact (se s n).1 ((siff s n (a s (n + 1))).2 ⟨i, by omega, h⟩)

private lemma ea (P : ℕ → ℕ → Prop) (S : Finset ℕ) :
    (∀ d ∈ S, ∃ N, ∀ n ≥ N, ¬ P d n) → ∃ N, ∀ n ≥ N, ∀ d ∈ S, ¬ P d n := by
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨0, fun _ _ d hd => (Finset.notMem_empty d hd).elim⟩
  | insert d S _ ih =>
    intro h
    obtain ⟨Nd, hd⟩ := h d (Finset.mem_insert_self d S)
    obtain ⟨Ns, hs⟩ := ih fun e he => h e (Finset.mem_insert_of_mem he)
    refine ⟨max Nd Ns, fun n hn e he => ?_⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hd n ((le_max_left Nd Ns).trans hn)
    · exact hs n ((le_max_right Nd Ns).trans hn) e he

private def rc (s p d : ℕ) : Prop := ∀ N, ∃ n ≥ N, a s n % 2 = p ∧ d ∈ digits (a s n)

private lemma rce (s : ℕ) : ∃ d < 10, rc s 0 d := by
  classical
  by_contra h
  obtain ⟨N, hN⟩ := ea (fun d n => a s n % 2 = 0 ∧ d ∈ digits (a s n)) (Finset.range 10) fun d hd => by
    obtain ⟨N, hN⟩ := not_forall.mp (fun hr => h ⟨d, Finset.mem_range.mp hd, hr⟩)
    exact ⟨N, fun n hn hp => hN ⟨n, hn, hp⟩⟩
  let n := 2 * N + s
  have hp : a s n % 2 = 0 := by rw [vp]; dsimp [n]; omega
  obtain ⟨d, hd⟩ := sd (a s n)
  exact hN n (by dsimp [n]; omega) d (Finset.mem_range.mpr (dlt hd)) ⟨hp, hd⟩

private lemma eab (s m : ℕ) : ∃ N, ∀ n ≥ N, m < a s n := by
  classical
  have hf : ∀ d ∈ Finset.range (m + 1), ∃ N, ∀ n ≥ N, a s n ≠ d := fun d _ => by
    by_cases hd : ∃ i, a s i = d
    · obtain ⟨i, hi⟩ := hd
      exact ⟨i + 1, fun n hn he => absurd (vinj s (hi.trans he.symm)) (by omega)⟩
    · exact ⟨0, fun n _ he => hd ⟨n, he⟩⟩
  obtain ⟨N, hN⟩ := ea (fun d n => a s n = d) (Finset.range (m + 1)) hf
  exact ⟨N, fun n hn => by by_contra hm; exact hN n hn (a s n) (Finset.mem_range.mpr (by omega)) rfl⟩

private lemma frc {s p d m : ℕ} (hr : rc s p d) (hm : m % 2 = 1 - p) (hd : d ∈ digits m) : ∃ n, a s n = m := by
  classical
  by_contra hmis
  obtain ⟨N, hN⟩ := eab s m
  obtain ⟨n, hn, _, hnd⟩ := hr N
  have hp' := vp s n
  refine (not_le_of_gt (hN (n + 1) (by omega))) (sl ⟨?_, by omega, ⟨d, hnd, hd⟩⟩)
  intro hs; obtain ⟨i, _, hi⟩ := (siff s n m).1 hs; exact hmis ⟨i, hi⟩

private lemma spr {s p d e : ℕ} (hr : rc s p d) (he : e < 10) : rc s (1 - p) e := fun N => by
  obtain ⟨i, _, _, hi⟩ := hr 0
  obtain ⟨x, hx, hp, hd, hxe⟩ := ls (dlt hi) he (r := 1 - p) (by omega) ((state s N).2.sup id)
  obtain ⟨n, hn⟩ := frc hr hp hd
  have hl : N < n := by
    by_contra hnot
    exact (not_le_of_gt hx) (Finset.le_sup (f := id) ((siff s N x).2 ⟨n, by omega, hn⟩))
  exact ⟨n, hl.le, by rw [hn]; exact ⟨hp, hxe⟩⟩

private lemma vsur (s : ℕ) : Function.Surjective (a s) := fun m => by
  obtain ⟨d, _, hd⟩ := rce s
  have hodd : ∀ e < 10, rc s 1 e := fun _ he => spr hd he
  have heven : ∀ e < 10, rc s 0 e := fun _ he => spr (hodd 0 (by omega)) he
  obtain ⟨e, he⟩ := sd m
  by_cases hm : m % 2 = 0
  · exact frc (hodd e (dlt he)) hm he
  · exact frc (heven e (dlt he)) (by omega) he

end OMA.P_oeis_a318698

theorem OMA.solution : type_of% @OMA.S_oeis_a318698.main :=
  open OMA.P_oeis_a318698 in ⟨⟨vinj 0, vsur 0⟩, ⟨vinj 1, vsur 1⟩⟩
