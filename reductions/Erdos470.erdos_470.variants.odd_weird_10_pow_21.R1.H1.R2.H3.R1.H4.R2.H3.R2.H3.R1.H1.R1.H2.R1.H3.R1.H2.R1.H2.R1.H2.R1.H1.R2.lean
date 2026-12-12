import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @billylubanski
-- In the branch with squarefree kernel divisible by 2619309 and 3 exactly once,
-- the first seven useful divisors cover [17,66].  Separate the small excess
-- equations from a growth estimate on the ordered proper divisors. Neither
-- remaining step involves a search for a pseudoperfect subset.
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2

def H1 : Prop := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      let a := (∑ x ∈ n.properDivisors, x) - n
      a ≠ 2 ∧ a ≠ 6
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)] 31 3 (10 ^ 21)

def H2 : Prop := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      let a := (∑ x ∈ n.properDivisors, x) - n
      17 ≤ a → ∀ d ∈ n.properDivisors, 23 < d → (
        min (a + 17) (d + 33) ≤ (∑ x ∈ n.properDivisors.filter (· < d), x))
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)] 31 3 (10 ^ 21)


lemma coreInterval (t : ℕ) (lo : 17 ≤ t) (hi : t ≤ 66) :
    ∃ T ⊆ ({1, 3, 7, 11, 17, 21, 23} : Finset ℕ), ∑ d ∈ T, d = t := by
  interval_cases t
  · exact ⟨{17}, by decide, by decide⟩
  · exact ⟨{1, 17}, by decide, by decide⟩
  · exact ⟨{1, 7, 11}, by decide, by decide⟩
  · exact ⟨{3, 17}, by decide, by decide⟩
  · exact ⟨{21}, by decide, by decide⟩
  · exact ⟨{1, 21}, by decide, by decide⟩
  · exact ⟨{23}, by decide, by decide⟩
  · exact ⟨{1, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 21}, by decide, by decide⟩
  · exact ⟨{3, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 23}, by decide, by decide⟩
  · exact ⟨{7, 21}, by decide, by decide⟩
  · exact ⟨{1, 7, 21}, by decide, by decide⟩
  · exact ⟨{7, 23}, by decide, by decide⟩
  · exact ⟨{1, 7, 23}, by decide, by decide⟩
  · exact ⟨{11, 21}, by decide, by decide⟩
  · exact ⟨{1, 11, 21}, by decide, by decide⟩
  · exact ⟨{11, 23}, by decide, by decide⟩
  · exact ⟨{1, 11, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 21}, by decide, by decide⟩
  · exact ⟨{3, 11, 23}, by decide, by decide⟩
  · exact ⟨{17, 21}, by decide, by decide⟩
  · exact ⟨{1, 17, 21}, by decide, by decide⟩
  · exact ⟨{17, 23}, by decide, by decide⟩
  · exact ⟨{1, 17, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 17, 21}, by decide, by decide⟩
  · exact ⟨{3, 17, 23}, by decide, by decide⟩
  · exact ⟨{21, 23}, by decide, by decide⟩
  · exact ⟨{1, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 7, 17, 21}, by decide, by decide⟩
  · exact ⟨{3, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 21, 23}, by decide, by decide⟩
  · exact ⟨{11, 17, 21}, by decide, by decide⟩
  · exact ⟨{1, 11, 17, 21}, by decide, by decide⟩
  · exact ⟨{7, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 7, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 17, 21}, by decide, by decide⟩
  · exact ⟨{3, 7, 21, 23}, by decide, by decide⟩
  · exact ⟨{11, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 11, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 7, 11, 17, 21}, by decide, by decide⟩
  · exact ⟨{3, 11, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 17, 21}, by decide, by decide⟩
  · exact ⟨{17, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 17, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 7, 11, 21, 23}, by decide, by decide⟩
  · exact ⟨{3, 17, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 17, 21, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 21, 23}, by decide, by decide⟩

lemma extendInterval (a : ℕ) (S : Finset ℕ)
    (seed : ({1, 3, 7, 11, 17, 21, 23} : Finset ℕ) ⊆ S)
    (gap : ∀ d ∈ S, 23 < d → min (a + 17) (d + 33) ≤ ∑ x ∈ S.filter (· < d), x)
    (t : ℕ) (lo : 17 ≤ t) (cap : t ≤ a) (hi : t + 17 ≤ ∑ x ∈ S, x) :
    ∃ T ⊆ S, ∑ x ∈ T, x = t := by
  let B : Finset ℕ := {1, 3, 7, 11, 17, 21, 23}
  have total : ∑ d ∈ B, d = 83 := by decide
  change B ⊆ S at seed
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    by_cases h : (S \ B).Nonempty
    · let d := (S \ B).max' h
      obtain ⟨hd, hdb⟩ := Finset.mem_sdiff.mp (Finset.max'_mem (S \ B) h)
      let U := S.erase d
      have hU : B ⊆ U := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hdb hx, seed hx⟩
      have hgap : ∀ y ∈ U, 23 < y →
          min (a + 17) (y + 33) ≤ ∑ x ∈ U.filter (· < y), x := by
        intro y hy hy23
        have hys := (Finset.mem_erase.mp hy).2
        have hyb : y ∉ B := by
          simp only [B, Finset.mem_insert, Finset.mem_singleton]
          omega
        have hyd : y ≤ d := Finset.le_max' _ _ (Finset.mem_sdiff.mpr ⟨hys, hyb⟩)
        refine (gap y hys hy23).trans (Finset.sum_le_sum_of_subset ?_)
        intro x hx
        obtain ⟨hs, hxy⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hs⟩, hxy⟩
      have hrec := ih U (Finset.erase_ssubset hd) hgap
      by_cases ht : t + 17 ≤ ∑ x ∈ U, x
      · obtain ⟨T, hT, he⟩ := hrec t lo cap ht hU
        exact ⟨T, hT.trans (Finset.erase_subset _ _), he⟩
      · have hbound : min (a + 17) (d + 33) ≤ ∑ x ∈ U, x := by
          by_cases hd23 : 23 < d
          · refine (gap d hd hd23).trans (Finset.sum_le_sum_of_subset ?_)
            intro x hx
            obtain ⟨hs, hxd⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_erase.mpr ⟨hxd.ne, hs⟩
          · have hc : (∑ x ∈ B, x) ≤ ∑ x ∈ U, x := Finset.sum_le_sum_of_subset hU
            omega
        have hsum : d + (∑ x ∈ U, x) = ∑ x ∈ S, x :=
          Finset.add_sum_erase S (fun x => x) hd
        obtain ⟨T, hT, he⟩ := hrec (t - d) (by omega) (by omega) (by omega) hU
        have hnot : d ∉ T := fun hdt => (Finset.mem_erase.mp (hT hdt)).1 rfl
        refine ⟨insert d T, Finset.insert_subset hd (hT.trans (Finset.erase_subset _ _)), ?_⟩
        rw [Finset.sum_insert hnot, he]
        omega
    · have eq : S = B := Finset.Subset.antisymm (by
        intro x hx
        by_contra hxB
        exact h ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxB⟩⟩) seed
      rw [eq, total] at hi
      rw [eq]
      exact coreInterval t lo (by omega)
lemma slotsDvd {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs) :
    (slots.map fun s => s.1 ^ s.2.1).prod ∣ (xs.map fun (p, e) => p ^ e).prod := by
  induction h with
  | nil => simp
  | @cons s x _ _ h _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_dvd_mul (by rw [h.2.1]; exact pow_dvd_pow _ h.2.2.1) ih

lemma tailFacts (l : List (ℕ × ℕ)) (h : ∀ x ∈ l, x.1.Prime ∧ 3 < x.1) :
    let m := (l.map fun (p, e) => p ^ e).prod
    Nat.Coprime 3 m ∧ Odd m := by
  induction l with
  | nil => exact ⟨by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨hp, hg⟩ := h x (List.mem_cons_self ..)
    obtain ⟨hc, ho⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have cp : Nat.Coprime 3 x.1 :=
      (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
    exact ⟨(cp.pow_right x.2).mul_right hc, ((hp.odd_of_ne_two (by omega)).pow).mul ho⟩

lemma excessMod (m : ℕ) (hc : Nat.Coprime 3 m) (ho : Odd m)
    (ha : (3 * m).Abundant) :
    ((∑ x ∈ (3 * m).properDivisors, x) - 3 * m) % 4 = 2 := by
  have hmult : (ArithmeticFunction.sigma 1) (3 * m) =
      (ArithmeticFunction.sigma 1) 3 * (ArithmeticFunction.sigma 1) m :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
  simp only [ArithmeticFunction.sigma_apply, pow_one] at hmult
  have h3 : (∑ x ∈ Nat.divisors 3, x) = 4 := by decide
  have hm : 3 * m ≠ 0 := by obtain ⟨k, hk⟩ := ho; omega
  rw [h3, ← Nat.insert_self_properDivisors hm,
    Finset.sum_insert Nat.self_notMem_properDivisors] at hmult
  unfold Nat.Abundant at ha
  obtain ⟨k, hk⟩ := ho
  omega

lemma finish {n : ℕ} (dv : 2619309 ∣ n) (hw : n.Weird)
    (hm : ((∑ x ∈ n.properDivisors, x) - n) % 4 = 2)
    (small : let a := (∑ x ∈ n.properDivisors, x) - n
             a ≠ 2 ∧ a ≠ 6)
    (grow : let a := (∑ x ∈ n.properDivisors, x) - n
            17 ≤ a → ∀ d ∈ n.properDivisors, 23 < d →
              min (a + 17) (d + 33) ≤ ∑ x ∈ n.properDivisors.filter (· < d), x) : False := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; simp at hm)
  have hbig := Nat.le_of_dvd hn dv
  let B : Finset ℕ := {1, 3, 7, 11, 17, 21, 23}
  have seed : B ⊆ n.properDivisors := by
    have chk : ∀ d ∈ B, d ∣ 2619309 ∧ d < 2619309 := by decide
    intro x hx
    exact Nat.mem_properDivisors.mpr ⟨(chk x hx).1.trans dv, lt_of_lt_of_le (chk x hx).2 hbig⟩
  let a := (∑ x ∈ n.properDivisors, x) - n
  have ha : n < ∑ x ∈ n.properDivisors, x := hw.1
  have cov : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = a := by
    by_cases lo : 17 ≤ a
    · exact extendInterval a _ seed (grow lo) a lo le_rfl (by unfold a; omega)
    · have tiny : a = 10 ∨ a = 14 := by
        change a ≠ 2 ∧ a ≠ 6 at small
        change a % 4 = 2 at hm
        omega
      rcases tiny with h | h
      · exact ⟨{3, 7}, Finset.Subset.trans (by decide : ({3, 7} : Finset ℕ) ⊆ B) seed, by rw [h]; decide⟩
      · exact ⟨{3, 11}, Finset.Subset.trans (by decide : ({3, 11} : Finset ℕ) ⊆ B) seed, by rw [h]; decide⟩
  obtain ⟨T, hs, ht⟩ := cov
  apply hw.2
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hs
  unfold a at ht
  omega

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 xs ys hxs hp n hn hw hd
  have small := h1 xs ys hxs hp hn hw.1 hd
  have gap := h2 xs ys hxs hp hn hw.1 hd
  refine finish ?_ hw ?_ small gap
  · have h := slotsDvd hxs.1
    unfold n
    rw [List.map_append, List.prod_append]
    exact dvd_mul_of_dvd_left h _
  · obtain ⟨⟨q,e⟩, tail, hh, _, rfl⟩ := List.forall₂_cons_left_iff.mp hxs.1
    have hq : 3 = q := hh.2.1
    have he : 1 = e := hh.2.2.2 rfl
    subst q
    subst e
    have hs := List.pairwise_cons.mp hp.2
    obtain ⟨hc, ho⟩ := tailFacts (tail ++ ys) fun x hx =>
      ⟨hp.1 x (List.mem_cons_of_mem _ hx), hs.1 x hx⟩
    exact excessMod _ hc ho hw.1


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2
