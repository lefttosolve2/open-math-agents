import OMAStatements.S_oeis_a352801

namespace OMA.R_oeis_a352801_R1

open OMA.S_oeis_a352801

private theorem sum_degrees {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∑ i : Fin n, ((Finset.univ.filter fun j => (i,j) ∈ S)).card = S.card := by
  have hf (i : Fin n) : ((Finset.univ.filter fun j => (i,j) ∈ S)).card = (S.filter fun p => p.1 = i).card := by
    apply Finset.card_nbij' (fun j => (i,j)) Prod.snd
    · intro j hj
      simpa [] using hj
    · rintro ⟨k,j⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hj, rfl⟩ := hp
      simpa [] using hj
    · intro j _; rfl
    · rintro ⟨k,j⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      simp [hp.2]
  simp_rw [hf]
  simpa using Finset.sum_card_fiberwise_eq_card_filter S Finset.univ Prod.fst

private theorem sum_ordered_pairs {n : ℕ} {S : Finset (Fin n × Fin n)} (h : RectFree S) :
    ∑ i : Fin n, ((Finset.univ.filter fun j => (i,j) ∈ S)).offDiag.card ≤ n*n - n := by
  let A := fun i => ((Finset.univ.filter fun j => (i,j) ∈ S)).offDiag
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint A := by
    intro i _ k _ hik
    apply Finset.disjoint_left.mpr
    intro p hi hk
    simp only [A, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
    exact h i k p.1 p.2 hik hi.2.2 ⟨hi.1, hi.2.1, hk.1, hk.2.1⟩
  have hs : Finset.univ.biUnion A ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp hi).2.2⟩
  simpa only [Finset.card_biUnion hd, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, A]
    using Finset.card_le_card hs

private theorem tangent (d t : ℕ) : (2*t)*d ≤ (d*d-d) + t*(t+1) := by
  have h : 2*(t:ℤ)*d + d ≤ d*d + t*(t+1) := by
    by_cases h : (d:ℤ) ≤ t
    · nlinarith [mul_nonneg (show 0 ≤ (t:ℤ)-d by omega) (show 0 ≤ (t:ℤ)+1-d by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ (d:ℤ)-t by omega) (show 0 ≤ (d:ℤ)-t-1 by omega)]
  have hn : 2*t*d+d ≤ d*d + t*(t+1) := by exact_mod_cast h
  omega

/-- Counting ordered column pairs gives a family of linear upper bounds on the number of ones. -/
theorem degree_bound {n : ℕ} {S : Finset (Fin n × Fin n)} (h : RectFree S) (t : ℕ) :
    (2*t)*S.card ≤ (n*n-n) + n*(t*(t+1)) := by
  have hl := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => tangent ((Finset.univ.filter fun j => (i,j) ∈ S)).card t)
  simp only [← Finset.mul_sum, sum_degrees, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  have hu := sum_ordered_pairs h
  simp only [Finset.offDiag_card] at hu
  norm_cast at hl
  apply le_trans _ (Nat.add_le_add_right hu (n*(t*(t+1))))
  convert hl using 1
  ring

/-- Existence of a polarity on a regular incidence design at each prime-power plane order.
Each row has q+1 ones, and two rows have at most one common column. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q →
    ∃ S : Finset (Fin (q*q+q+1) × Fin (q*q+q+1)), Symm S ∧ RectFree S ∧
      ∀ i : Fin (q*q+q+1), (S.filter fun p => p.1 = i).card = q+1

/-- At every remaining order, find a rectangle-free incidence relation of at least the
prescribed size that admits a polarity between the two vertex classes. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ q : ℕ, IsPrimePow q → n ≠ q*q+q+1) →
    ∀ T : Finset (Fin n × Fin n), RectFree T →
      ∃ U : Finset (Fin n × Fin n), RectFree U ∧ T.card ≤ U.card ∧
        ∃ f : Equiv.Perm (Fin n), ∀ i j, (i, f j) ∈ U ↔ (j, f i) ∈ U

private lemma of_polarity {n : ℕ} {U : Finset (Fin n × Fin n)}
    (hu : RectFree U) (f : Equiv.Perm (Fin n))
    (hf : ∀ i j, (i,f j) ∈ U ↔ (j,f i) ∈ U) :
    ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = U.card := by
  let e := (Equiv.refl (Fin n)).prodCongr f.symm
  let S := U.map e.toEmbedding
  have hm (i j : Fin n) : (i,j) ∈ S ↔ (i,f j) ∈ U := by
    change (i,j) ∈ U.map e.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    rfl
  refine ⟨S, ?_, ?_, Finset.card_map _⟩
  · intro i j
    simpa only [hm] using hf i j
  · intro i k j l hik hjl hc
    simp only [hm] at hc
    exact hu i k (f j) (f l) hik (f.injective.ne hjl) hc

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352801.main := by
  intro h1 h2 n hn
  have dom (T : Finset (Fin n × Fin n)) (ht : RectFree T) :
      ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ T.card ≤ S.card := by
    by_cases hp : ∃ q : ℕ, IsPrimePow q ∧ n = q*q+q+1
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨S, hs, hr, row⟩ := h1 q hq
      have hc : S.card = (q*q+q+1)*(q+1) := by
        simpa [row] using (Finset.sum_card_fiberwise_eq_card_filter S Finset.univ Prod.fst).symm
      refine ⟨S,hs,hr,?_⟩
      rw [hc]
      have hb := degree_bound ht q
      have sub : (q*q+q+1)*(q*q+q+1)-(q*q+q+1) = (q*q+q+1)*(q*q+q) := by
        rw [← Nat.mul_sub_one]; simp
      rw [sub] at hb
      apply Nat.le_of_mul_le_mul_left (c := 2*q) _ (Nat.mul_pos (by decide) hq.pos)
      convert hb using 1
      ring
    · obtain ⟨U, hu, htu, f, hf⟩ := h2 n hn (fun q hq he => hp ⟨q,hq,he⟩) T ht
      obtain ⟨S, hs, hr, he⟩ := of_polarity hu f hf
      exact ⟨S, hs, hr, he.symm ▸ htu⟩
  intro m
  constructor
  · rintro ⟨⟨U, _, hu, he⟩, hub⟩
    refine ⟨⟨U, hu, he⟩, ?_⟩
    rintro k ⟨T, ht, rfl⟩
    obtain ⟨S, hs, hr, hts⟩ := dom T ht
    exact hts.trans (hub ⟨S, hs, hr, rfl⟩)
  · rintro ⟨⟨T, ht, rfl⟩, hub⟩
    obtain ⟨S, hs, hr, hts⟩ := dom T ht
    refine ⟨⟨S, hs, hr, le_antisymm (hub ⟨S, hr, rfl⟩) hts⟩, ?_⟩
    rintro k ⟨U, _, hu, he⟩
    exact hub ⟨U, hu, he⟩

end OMA.R_oeis_a352801_R1
