import FormalConjectures.ErdosProblems.«657»
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

section
open Finset Filter SimpleGraph TripartiteFromTriangles
open scoped Pointwise

private def idx (A : Finset ℝ) [DecidableEq ℝ] : Finset (↥(A - A) × ↥A × ↥(A + A)) :=
  univ.map ⟨fun ab : ↥A × ↥A => (⟨ab.1.1 - ab.2.1, mem_sub.2 ⟨_, ab.1.2, _, ab.2.2, rfl⟩⟩, ab.1, ⟨ab.1.1 + ab.2.1, mem_add.2 ⟨_, ab.1.2, _, ab.2.2, rfl⟩⟩),
    fun x y h => by
      have h1 : x.1 = y.1 := congrArg (·.2.1) h; have h2 : x.1.1 + x.2.1 = y.1.1 + y.2.1 := congrArg (·.2.2.1) h
      exact Prod.ext h1 (Subtype.ext (by rw [h1] at h2; linarith))⟩

private lemma mi {A : Finset ℝ} [DecidableEq ℝ] {l : ↥(A - A)} {m : ↥A} {r : ↥(A + A)} :
    (l, m, r) ∈ idx A ↔ m.1 - l.1 ∈ A ∧ r.1 = m.1 + (m.1 - l.1) := by
  rw [idx, Finset.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, -, h⟩
    have h1 : a.1 - b.1 = l.1 := congrArg (·.1.1) h; have h3 : a.1 + b.1 = r.1 := congrArg (·.2.2.1) h
    obtain rfl : a = m := congrArg (·.2.1) h
    exact ⟨by convert b.2 using 1; linarith, by linarith⟩
  · rintro ⟨hb, hr⟩; exact ⟨(m, ⟨_, hb⟩), mem_univ _, Prod.ext (Subtype.ext (sub_sub_cancel _ _)) (Prod.ext rfl (Subtype.ext hr.symm))⟩

private instance (A : Finset ℝ) [DecidableEq ℝ] : ExplicitDisjoint (idx A) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ _ h h' <;> apply Subtype.ext <;> linarith [(mi.1 h).2, (mi.1 h').2]

private lemma bs (C : ℝ) (hC : 0 ≤ C) : ∃ B : ℕ, ∀ A : Finset ℝ, B ≤ #A → (A : Set ℝ).IsIsoscelesFree → C * #A ≤ distinctDistances A := by
  classical
  let K := 2 * C + 1; let M := K ^ 2 + K + 1; let ε := 1 / M ^ 2
  have hK : 0 < K := by dsimp [K]; linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have he : 0 < ε := by dsimp [ε]; positivity
  let δ := triangleRemovalBound ε; have hd : 0 < δ := triangleRemovalBound_pos he
  obtain ⟨B, hB⟩ := exists_nat_gt (max 0 (1 / δ))
  refine ⟨B, fun A hcard hfree => ?_⟩
  by_contra! hsmall
  have hN : (0 : ℝ) < #A := (lt_of_le_of_lt (le_max_left 0 (1 / δ)) hB).trans_le (by exact_mod_cast hcard)
  have hN1 : (1 : ℝ) ≤ #A := by exact_mod_cast hN
  have hDb : #(A - A) ≤ 2 * distinctDistances A + 1 := by
    let D := distanceSet A
    have hs : A - A ⊆ insert 0 (D ∪ -D) := fun x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hx
      by_cases h : a = b
      · simp [h]
      have hd' : dist a b ∈ D := mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨ha, hb, h⟩, rfl⟩
      rw [Real.dist_eq] at hd'; rcases abs_choice (a - b) with h' | h' <;> simp_all
    have hcu := card_union_le D (-D); rw [card_neg] at hcu
    have := (card_le_card hs).trans (card_insert_le _ _); change _ ≤ 2 * #D + 1; omega
  have hDiff : (#(A - A) : ℝ) ≤ K * #A := by
    have : (#(A - A) : ℝ) ≤ 2 * (distinctDistances A : ℝ) + 1 := by exact_mod_cast hDb
    dsimp [K]; nlinarith
  have hSum : (#(A + A) : ℝ) ≤ K ^ 2 * #A := by
    have hsb : (#(A + A) : ℝ) ≤ ((#(A - A) : ℝ) / #A) ^ 2 * #A := by
      simpa [two_nsmul] using NNRat.cast_le (K := ℝ).2 (pluennecke_ruzsa_inequality_nsmul_sub (card_pos.1 (by exact_mod_cast hN)) A 2)
    refine hsb.trans ?_; gcongr; exact (div_le_iff₀ hN).2 hDiff
  let t := idx A; have htcard : #t = #A ^ 2 := by simp [t, idx, Fintype.card_prod, sq]
  let : NoAccidental t := ⟨fun _ _ _ _ _ _ ha hb hc => by
    obtain ⟨h1, ha'⟩ := mi.1 ha; obtain ⟨h2, hb'⟩ := mi.1 hb; obtain ⟨h3, -⟩ := mi.1 hc
    have h3ap : ThreeAPFree (A : Set ℝ) := fun a ha b hb c hc habc => by_contra fun hab =>
      hfree ha hb hc hab (fun e => hab (by linarith)) (fun e => hab (by linarith))
        (.inl (by rw [Real.dist_eq, Real.dist_eq, show a - b = b - c by linarith]))
    have := h3ap h1 h2 h3 (by linarith); exact .inl (Subtype.ext (by linarith))⟩
  let v := #(A - A) + #A + #(A + A)
  have hvu : (v : ℝ) ≤ M * #A := by dsimp [v, M]; push_cast; nlinarith
  have hvl : (#A : ℝ) ≤ v := by exact_mod_cast (show #A ≤ v by dsimp [v]; omega)
  have hcnt : ε * ((v ^ 2 : ℕ) : ℝ) ≤ #t := by
    rw [htcard]; push_cast
    calc ε * (v : ℝ) ^ 2 ≤ ε * (M * #A) ^ 2 := by gcongr
      _ = (#A : ℝ) ^ 2 := by dsimp [ε]; field_simp
  have htri : δ * (v : ℝ) ^ 3 ≤ (#A : ℝ) ^ 2 := by
    simpa [δ, v, add_assoc, card_triangles, htcard] using (farFromTriangleFree t (by simpa [v] using hcnt)).le_card_cliqueFinset
  have hc : (#A : ℝ) * δ ≤ 1 := le_of_mul_le_mul_right (a := (#A : ℝ) ^ 2) (by
    linarith [(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN.le hvl 3) hd.le).trans htri]) (pow_pos hN 2)
  exact (not_lt_of_ge ((le_div_iff₀ hd).2 hc)) <| (lt_of_le_of_lt (le_max_right 0 (1 / δ)) hB).trans_le (by exact_mod_cast hcard)

theorem OMA.solution : type_of% @Erdos657.erdos_657.variants.dim_one := by
  classical
  let S (n : ℕ) : Set ℕ := {d | ∃ A : Finset ℝ, #A = n ∧ (A : Set ℝ).IsIsoscelesFree ∧ distinctDistances A = d}
  let f (n : ℕ) : ℝ := if (S n).Nonempty then ((sInf (S n) : ℕ) : ℝ) / n else n
  refine ⟨f, tendsto_atTop.2 fun C => ?_, fun n A hn hA => ?_⟩
  · obtain ⟨B, hB⟩ := bs (max C 0) (le_max_right _ _); obtain ⟨B', hB'⟩ := exists_nat_gt (max C 0)
    filter_upwards [eventually_ge_atTop (max B B')] with n hn
    have hCn : max C 0 < (n : ℝ) := hB'.trans_le (by exact_mod_cast (le_max_right B B').trans hn)
    have hnpos : (0 : ℝ) < n := (le_max_right C 0).trans_lt hCn
    by_cases h : (S n).Nonempty
    · obtain ⟨A, hcard, hA, hdist⟩ := Nat.sInf_mem h
      simp only [f, if_pos h]; rw [← hdist, le_div_iff₀ hnpos, ← hcard]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (hB A (hcard ▸ (le_max_left B B').trans hn) hA)
    · simp only [f, if_neg h]; exact (le_max_left C 0).trans hCn.le
  · have hmem : distinctDistances A ∈ S n := ⟨A, hn, hA, rfl⟩
    simp only [f, if_pos (show (S n).Nonempty from ⟨_, hmem⟩)]
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [div_mul_cancel₀ _ (by exact_mod_cast hn0 : (n : ℝ) ≠ 0)]; exact_mod_cast Nat.sInf_le hmem

end
