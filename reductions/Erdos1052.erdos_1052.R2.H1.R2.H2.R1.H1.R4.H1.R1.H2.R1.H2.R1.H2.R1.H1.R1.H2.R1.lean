import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (T : Finset ℕ) (q : ℕ → ℕ),
    (∀ e ∈ T, q e ∈ n.primeFactors ∧ q e ≠ p ∧ (q e : ZMod p) = a ∧
      n.factorization (q e) = e ∧ orderOf a ∣ e + e ∧ ¬ orderOf a ∣ e) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → ¬ x ∣ y) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → q x < q y) → T.card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (T : Finset ℕ) (q : ℕ → ℕ),
    (∀ e ∈ T, q e ∈ n.primeFactors ∧ q e ≠ p ∧ (q e : ZMod p) = a ∧
      n.factorization (q e) = e ∧ orderOf a ∣ e + e ∧ ¬ orderOf a ∣ e) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → ¬ x ∣ y) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → q x > q y) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + B * (A + 1), ?_⟩
  intro n hn hc p hp ho hm he a T hw hac
  let q (e : ℕ) := if h : e ∈ T then (hw e h).choose else 0
  have spec (e) (h : e ∈ T) := (hw e h).choose_spec
  have witness (e) (h : e ∈ T) : q e ∈ n.primeFactors ∧ q e ≠ p ∧
      (q e : ZMod p) = a ∧ n.factorization (q e) = e ∧ orderOf a ∣ e + e ∧
      ¬ orderOf a ∣ e := by simpa [q, h] using spec e h
  let good (x : ℕ) (S : Finset ℕ) : Prop :=
    (∀ t ∈ S, t < x ∧ q t < q x) ∧ (∀ t ∈ S, ∀ u ∈ S, t < u → q t < q u)
  let chains (x : ℕ) := T.powerset.filter (good x)
  have mem (x) (S : Finset ℕ) : S ∈ chains x ↔ S ⊆ T ∧ good x S := by
    simp only [chains, Finset.mem_filter, Finset.mem_powerset]
  have nonempty (x) : (chains x).Nonempty := ⟨∅, by simp [mem, good]⟩
  choose C hC hmax using fun x => (chains x).exists_max_image Finset.card (nonempty x)
  let rank := fun x => (C x).card
  have incr (x y) (hx : x ∈ T) (hlt : x < y) (hq : q x < q y) : rank x < rank y := by
    obtain ⟨hs, hall, hchain⟩ := (mem x _).mp (hC x)
    have hnew : insert x (C x) ∈ chains y := by
      apply (mem y _).mpr
      refine ⟨Finset.insert_subset hx hs, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨hlt, hq⟩
        · exact ⟨lt_trans (hall t ht).1 hlt, lt_trans (hall t ht).2 hq⟩
      · intro t ht u hu htu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp ht with rfl | ht
          · omega
          · exact (hall t ht).2
        · rcases Finset.mem_insert.mp ht with rfl | ht
          · exact False.elim ((asymm htu) (hall u hu).1)
          · exact hchain t ht u hu htu
    have h := hmax y _ hnew
    have hx' : x ∉ C x := fun h => (lt_irrefl x) (hall x h).1
    simpa [rank, Finset.card_insert_of_notMem hx', Nat.succ_le_iff] using h
  have ranks : T.image rank ⊆ Finset.range (A + 1) := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hs, _, hchain⟩ := (mem x _).mp (hC x)
    have sub := hs
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (hA n hn hc p hp ho hm (by omega) a (C x) q
      (fun e h => witness e (sub h)) (fun e h f j => hac e (sub h) f (sub j)) hchain)
  have fibers (k) (_ : k ∈ T.image rank) : (T.filter (fun x => rank x = k)).card ≤ B := by
    apply hB n hn hc p hp ho hm (by omega) a _ q
      (fun e h => witness e (Finset.mem_filter.mp h).1)
      (fun e h f j => hac e (Finset.mem_filter.mp h).1 f (Finset.mem_filter.mp j).1)
    intro x hx y hy hlt
    obtain ⟨hx, hrx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hry⟩ := Finset.mem_filter.mp hy
    have hne : q x ≠ q y := by
      intro eq
      have ex := (witness x hx).2.2.2.1
      have ey := (witness y hy).2.2.2.1
      rw [eq] at ex
      omega
    by_contra! h
    have hi := incr x y hx hlt (lt_of_le_of_ne h hne)
    omega
  have hb := Finset.card_le_mul_card_image T B fibers
  have hr := Finset.card_le_card ranks
  rw [Finset.card_range] at hr
  exact (hb.trans (Nat.mul_le_mul_left B hr)).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
