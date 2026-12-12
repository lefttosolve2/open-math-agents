import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R2

/-!
Proof of `OMA.R_Erdos1174_erdos_1174_parts_ii_R2.H1`: existence of a universal
decoding table `D : Sym2 ℕ → ℕ` for countable edge-colored graphs.

We define `D s(a, b)` as the exponent of the `(min a b)`-th prime in the prime
factorization of `max a b`. Given any countable set `A ⊆ V` and coloring `c`,
we enumerate `A` via `e : ℕ → V` and recursively build a strictly increasing
sequence `g : ℕ → ℕ` where `g (n + 1)` encodes all colors `c s(e i, e (n + 1))`
for `i ≤ n` in the exponents of the `(g i)`-th primes, multiplied by the
`(g n + 1)`-th prime to guarantee strict monotonicity.
-/

namespace OMA.Erdos1174R2H1

private noncomputable def decode : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => (max a b).factorization (Nat.nth Nat.Prime (min a b)),
    fun a b => by dsimp only; rw [max_comm, min_comm]⟩

private lemma nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private noncomputable def seq {V : Type} (e : ℕ → V) (c : Sym2 V → ℕ) : ℕ → ℕ
  | 0 => 2
  | n + 1 =>
      (∏ i : Fin (n + 1),
        (Nat.nth Nat.Prime (seq e c i.val)) ^ (c s(e i.val, e (n + 1)))) *
        Nat.nth Nat.Prime (seq e c n + 1)

private lemma seq_prod_pos {V : Type} (e : ℕ → V) (c : Sym2 V → ℕ) (n : ℕ) :
    0 < ∏ i : Fin (n + 1),
      (Nat.nth Nat.Prime (seq e c i.val)) ^ (c s(e i.val, e (n + 1))) :=
  Finset.prod_pos fun i _ => pow_pos (nth_prime_prime (seq e c i.val)).pos _

private lemma seq_strictMono {V : Type} (e : ℕ → V) (c : Sym2 V → ℕ) :
    StrictMono (seq e c) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hprod : 1 ≤ ∏ i : Fin (n + 1),
      (Nat.nth Nat.Prime (seq e c i.val)) ^ (c s(e i.val, e (n + 1))) :=
    seq_prod_pos e c n
  have hnth : seq e c n + 1 ≤ Nat.nth Nat.Prime (seq e c n + 1) :=
    nth_prime_strictMono.id_le _
  have hmul : Nat.nth Nat.Prime (seq e c n + 1) ≤ seq e c (n + 1) := by
    simpa [seq] using Nat.mul_le_mul_right (Nat.nth Nat.Prime (seq e c n + 1)) hprod
  omega

private lemma seq_factorization {V : Type} (e : ℕ → V) (c : Sym2 V → ℕ)
    {i n : ℕ} (hin : i < n) :
    (seq e c n).factorization (Nat.nth Nat.Prime (seq e c i)) = c s(e i, e n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hin))
  have hprod_ne :
      (∏ j : Fin (m + 1),
        (Nat.nth Nat.Prime (seq e c j.val)) ^ (c s(e j.val, e (m + 1)))) ≠ 0 :=
    (seq_prod_pos e c m).ne'
  have hq_prime : (Nat.nth Nat.Prime (seq e c m + 1)).Prime := nth_prime_prime _
  have hq_ne : Nat.nth Nat.Prime (seq e c m + 1) ≠ 0 := hq_prime.ne_zero
  have hp_ne_q :
      Nat.nth Nat.Prime (seq e c m + 1) ≠ Nat.nth Nat.Prime (seq e c i) := by
    intro heq
    have h1 := nth_prime_strictMono.injective heq
    have h2 : seq e c i ≤ seq e c m :=
      (seq_strictMono e c).monotone (Nat.lt_succ_iff.mp hin)
    omega
  rw [seq, Nat.factorization_mul hprod_ne hq_ne, Finsupp.add_apply]
  rw [hq_prime.factorization, Finsupp.single_eq_of_ne hp_ne_q.symm, add_zero]
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (nth_prime_prime _).ne_zero),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ⟨i, hin⟩]
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (nth_prime_prime _).factorization_self, mul_one]
  · intro j _ hji
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (nth_prime_prime _).factorization, Finsupp.single_eq_of_ne, mul_zero]
    intro heq
    exact hji (Fin.ext ((seq_strictMono e c).injective (nth_prime_strictMono.injective heq.symm)))
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

end OMA.Erdos1174R2H1

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_ii_R2.H1 := by
  classical
  refine ⟨OMA.Erdos1174R2H1.decode, ?_⟩
  intro V A hA c
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨fun _ => 0, Set.injOn_empty _, fun _ hx => hx.elim⟩
  obtain ⟨e, he⟩ := hA.exists_eq_range hAne
  let idx : ∀ x : V, x ∈ A → ℕ := fun x hx => (he ▸ hx : x ∈ Set.range e).choose
  have hidx : ∀ (x : V) (hx : x ∈ A), e (idx x hx) = x :=
    fun x hx => (he ▸ hx : x ∈ Set.range e).choose_spec
  let f : V → ℕ := fun x => if hx : x ∈ A then OMA.Erdos1174R2H1.seq e c (idx x hx) else 0
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [f, dif_pos hx, dif_pos hy] at hxy
    have hi : idx x hx = idx y hy := (OMA.Erdos1174R2H1.seq_strictMono e c).injective hxy
    rw [← hidx x hx, ← hidx y hy, hi]
  · intro x hx y hy hxy
    simp only [f, dif_pos hx, dif_pos hy]
    change (max (OMA.Erdos1174R2H1.seq e c (idx x hx)) (OMA.Erdos1174R2H1.seq e c (idx y hy))).factorization
        (Nat.nth Nat.Prime (min (OMA.Erdos1174R2H1.seq e c (idx x hx))
          (OMA.Erdos1174R2H1.seq e c (idx y hy)))) = c s(x, y)
    have hne : idx x hx ≠ idx y hy := by
      intro h
      exact hxy (by rw [← hidx x hx, ← hidx y hy, h])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hseq_lt := OMA.Erdos1174R2H1.seq_strictMono e c hlt
      rw [max_eq_right hseq_lt.le, min_eq_left hseq_lt.le,
        OMA.Erdos1174R2H1.seq_factorization e c hlt, hidx x hx, hidx y hy]
    · have hseq_lt := OMA.Erdos1174R2H1.seq_strictMono e c hgt
      rw [max_eq_left hseq_lt.le, min_eq_right hseq_lt.le,
        OMA.Erdos1174R2H1.seq_factorization e c hgt, hidx y hy, hidx x hx, Sym2.eq_swap]
