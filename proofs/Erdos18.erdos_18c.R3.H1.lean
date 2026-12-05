import OMAReductions.R_Erdos18_erdos_18c_R3

-- Proof of Erdos18.erdos_18c.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos18.erdos_18c.R3.H1`

Proves the multiplicative subadditivity theorem for `Erdos18.practicalH`:
for any positive practical numbers `a, b ≥ 1`,
`Erdos18.practicalH (a * b) ≤ Erdos18.practicalH a + Erdos18.practicalH b`.
Writing `r = q * b + rem` with `0 ≤ rem < b` and `0 ≤ q ≤ a`, optimal divisor representations
of `q` (scaled by `b`, so all elements are `≥ b`) and `rem` (all elements `≤ rem < b`) are
automatically disjoint subsets of `(a * b).divisors`.
-/

namespace OMA.P_Erdos18_erdos_18c_R3_H1

open Finset

lemma practicalH_le_of_rep (n K : ℕ)
    (hrep : ∀ r ∈ Finset.Icc 1 n,
      ∃ S : Finset ℕ, S ⊆ n.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r) :
    Erdos18.practicalH n ≤ K := by
  unfold Erdos18.practicalH
  refine Finset.sup_le fun r hr => ?_
  obtain ⟨S, hSsub, hScard, hSsum⟩ := hrep r hr
  have hmem : S.card ∈ {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧
      r ∈ subsetSums (D : Set ℕ)} :=
    ⟨S, hSsub, rfl, S, by simp, by simpa [id] using hSsum.symm⟩
  exact (Nat.sInf_le hmem).trans hScard

lemma exists_rep_of_isPractical {m : ℕ} (hm : Nat.IsPractical m) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    ∃ S : Finset ℕ, S ⊆ m.divisors ∧ S.card ≤ Erdos18.practicalH m ∧ ∑ d ∈ S, d = r := by
  have hmem_Icc : r ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hr1, hrm⟩
  let A : Set ℕ := {k | ∃ D : Finset ℕ, D ⊆ m.divisors ∧ D.card = k ∧ r ∈ subsetSums (D : Set ℕ)}
  have hne : A.Nonempty := ⟨m.divisors.card, m.divisors, Finset.Subset.refl _, rfl, hm r hrm⟩
  obtain ⟨D, hDsub, hDcard, B, hBsub, hBsum⟩ := Nat.sInf_mem hne
  have hBsubD : B ⊆ D := Finset.coe_subset.mp hBsub
  have hBcard : B.card ≤ Erdos18.practicalH m := by
    calc B.card ≤ D.card := Finset.card_le_card hBsubD
      _ = sInf A := hDcard
      _ ≤ Erdos18.practicalH m := Finset.le_sup (f := fun x => sInf {k | ∃ D : Finset ℕ,
            D ⊆ m.divisors ∧ D.card = k ∧ x ∈ subsetSums (D : Set ℕ)}) hmem_Icc
  exact ⟨B, hBsubD.trans hDsub, hBcard, by simpa [id] using hBsum.symm⟩

lemma practicalH_mul_le {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ha : Nat.IsPractical a) (hb : Nat.IsPractical b) :
    Erdos18.practicalH (a * b) ≤ Erdos18.practicalH a + Erdos18.practicalH b := by
  apply practicalH_le_of_rep (a * b) (Erdos18.practicalH a + Erdos18.practicalH b)
  intro r hr
  obtain ⟨hr1, hrab⟩ := Finset.mem_Icc.mp hr
  set q := r / b
  set rem := r % b
  have hdiv : b * q + rem = r := Nat.div_add_mod r b
  have hrem_lt : rem < b := Nat.mod_lt r (by omega)
  have hq_le : q ≤ a := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hrab)
  have hab0 : a * b ≠ 0 := by positivity
  by_cases hq0 : q = 0
  · have hrem_eq : rem = r := by
      rw [hq0, mul_zero, zero_add] at hdiv
      exact hdiv
    obtain ⟨S2, hS2sub, hS2card, hS2sum⟩ := exists_rep_of_isPractical hb (by omega) (by omega)
    refine ⟨S2, ?_, by omega, by omega⟩
    intro x hx
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (hS2sub hx)).trans (dvd_mul_left b a), hab0⟩
  · obtain ⟨S1, hS1sub, hS1card, hS1sum⟩ := exists_rep_of_isPractical ha (Nat.pos_of_ne_zero hq0) hq_le
    let S1' : Finset ℕ := S1.image (· * b)
    have hS1'_sub : S1' ⊆ (a * b).divisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors (hS1sub hd)) b, hab0⟩
    have hS1'_card : S1'.card = S1.card :=
      Finset.card_image_of_injective S1 (fun x y h => mul_right_cancel₀ (by omega) h)
    have hS1'_sum : ∑ x ∈ S1', x = b * q := by
      rw [Finset.sum_image (fun x _ y _ h => mul_right_cancel₀ (by omega) h)]
      calc ∑ d ∈ S1, d * b = (∑ d ∈ S1, d) * b := (Finset.sum_mul S1 _ _).symm
        _ = b * q := by rw [hS1sum, mul_comm]
    by_cases hrem0 : rem = 0
    · exact ⟨S1', hS1'_sub, by omega, by omega⟩
    · obtain ⟨S2, hS2sub, hS2card, hS2sum⟩ :=
        exists_rep_of_isPractical hb (Nat.pos_of_ne_zero hrem0) hrem_lt.le
      have hdisj : Disjoint S1' S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx1
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (hS1sub hd)
        have hge : b ≤ d * b := Nat.le_mul_of_pos_left b hd_pos
        have hle : d * b ≤ ∑ y ∈ S2, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx2
        omega
      refine ⟨S1' ∪ S2, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact hS1'_sub h1
        · exact Nat.mem_divisors.mpr
            ⟨(Nat.dvd_of_mem_divisors (hS2sub h2)).trans (dvd_mul_left b a), hab0⟩
      · rw [Finset.card_union_of_disjoint hdisj, hS1'_card]
        omega
      · rw [Finset.sum_union hdisj, hS1'_sum, hS2sum]
        omega

end OMA.P_Erdos18_erdos_18c_R3_H1

theorem OMA.solution : OMA.R_Erdos18_erdos_18c_R3.H1 :=
  ⟨fun _ _ ha1 hb1 ha hb => OMA.P_Erdos18_erdos_18c_R3_H1.practicalH_mul_le ha1 hb1 ha hb,
   fun n K hrep => OMA.P_Erdos18_erdos_18c_R3_H1.practicalH_le_of_rep n.factorial K hrep⟩
