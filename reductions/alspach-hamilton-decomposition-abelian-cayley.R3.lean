import OMAStatements.S_alspach_hamilton_decomposition_abelian_cayley
import Mathlib

/-!
Reduction of Alspach's conjecture (`alspach-hamilton-decomposition-abelian-cayley`) by
unconditionally resolving the `2`-valent case (`k = 1`, handling both `A ≅ ℤ₂ × ℤ₂` and cyclic
`A ≅ ℤₙ`), proving the order lower bound `2k + 1 ≤ |A|`, and splitting the remaining frontier
into `2 ≤ k ≤ 3` (`H1`, `4`- and `6`-regular abelian Cayley graphs) and `4 ≤ k` (`H2`).
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R3

open OMA.S_alspach_hamilton_decomposition_abelian_cayley SimpleGraph

private lemma card_ge_two_mul_add_one {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (k : ℕ) (h0 : (0 : A) ∉ S) (hcard : S.card = 2 * k) :
    2 * k + 1 ≤ Fintype.card A := by
  have hsub : S ⊆ Finset.univ.erase (0 : A) := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hx), Finset.mem_univ x⟩
  have hle := Finset.card_le_card hsub
  have herase : (Finset.univ.erase (0 : A)).card + 1 = Fintype.card A := by
    simpa [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ (0 : A))
  omega

private lemma cayley_adj_iff {A : Type} [AddCommGroup A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (x y : A) :
    (cayley S).Adj x y ↔ y - x ∈ S := by
  simp only [cayley, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [neg_sub] using hneg (x - y) h
  · intro h
    refine ⟨fun hEq => h0 (by simpa [hEq] using h), Or.inl h⟩

private lemma walk_from_zero {A : Type} [AddCommGroup A] [DecidableEq A]
    (S : Finset A) (s : A) (hs : s ∈ S) (h0 : (0 : A) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) :
    ∀ m : ℕ, ∃ p : (cayley S).Walk (0 : A) (m • s),
      p.length = m ∧ p.support = (List.range (m + 1)).map (fun j => j • s) ∧
      p.edges = (List.range m).map (fun j => s(j • s, (j + 1) • s)) := by
  intro m
  induction m with
  | zero =>
    rw [zero_nsmul]
    exact ⟨Walk.nil, rfl, by simp, rfl⟩
  | succ m ih =>
    obtain ⟨p, hlen, hsup, hedges⟩ := ih
    have hadj : (cayley S).Adj (m • s) ((m + 1) • s) := by
      rw [cayley_adj_iff S h0 hneg]
      have hdiff : (m + 1) • s - m • s = s := by
        rw [add_nsmul, one_nsmul, add_sub_cancel_left]
      rwa [hdiff]
    refine ⟨p.concat hadj, ?_, ?_, ?_⟩
    · rw [Walk.length_concat, hlen]
    · rw [Walk.support_concat, hsup]
      simp [List.range_succ]
    · rw [Walk.edges_concat, List.concat_eq_append, hedges]
      simp [List.range_succ]

private lemma k_eq_one_case {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hcard : S.card = 2)
    (hconn : (cayley S).Connected) :
    ∃ (u : Fin 1 → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges) := by
  have hA3 : 3 ≤ Fintype.card A := by
    have := card_ge_two_mul_add_one S 1 h0 (by omega); omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  by_cases hinv : s = -s
  · have hs2 : s + s = 0 := by rw [← add_neg_cancel s, ← hinv]
    have hother : ∃ t ∈ S, t ≠ s := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card (show S ⊆ {s} from fun x hx => Finset.mem_singleton.mpr (hall x hx))
      simp at hle; omega
    obtain ⟨t, ht, hts⟩ := hother
    have hS_eq : S = {s, t} := by
      have hsub : ({s, t} : Finset A) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hts.symm, hcard])).symm
    have hnt : -t = t := by
      have hmem : -t ∈ ({s, t} : Finset A) := hS_eq ▸ hneg t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exfalso
        have : t = -s := by rw [← h1, neg_neg]
        exact hts (this.trans hinv.symm)
      · exact h2
    have ht2 : t + t = 0 := by rw [← add_neg_cancel t, hnt]
    have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
    have ht0 : t ≠ 0 := fun h => h0 (h ▸ ht)
    have hst0 : s + t ≠ 0 := fun h => hts ((eq_neg_of_add_eq_zero_right h).trans hinv.symm)
    have hst_s : s + t ≠ s := fun h => ht0 (by simpa using h)
    have hst_t : s + t ≠ t := fun h => hs0 (by simpa using h)
    have h4 : ∀ x : A, x = 0 ∨ x = s ∨ x = s + t ∨ x = t := by
      intro x
      obtain ⟨p⟩ := hconn.preconnected (0 : A) x
      have hstep : ∀ {a b : A}, (a = 0 ∨ a = s ∨ a = s + t ∨ a = t) → (cayley S).Adj a b →
          b = 0 ∨ b = s ∨ b = s + t ∨ b = t := by
        intro a b ha hab
        rw [cayley_adj_iff S h0 hneg, hS_eq, Finset.mem_insert, Finset.mem_singleton] at hab
        rcases hab with hba | hba
        · have hb : b = a + s := eq_add_of_sub_eq' hba
          rcases ha with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (by simp [hb]))
          · exact Or.inl (by rw [hb, hs2])
          · exact Or.inr (Or.inr (Or.inr (by rw [hb, add_comm s t, add_assoc, hs2, add_zero])))
          · exact Or.inr (Or.inr (Or.inl (by rw [hb, add_comm])))
        · have hb : b = a + t := eq_add_of_sub_eq' hba
          rcases ha with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (by simp [hb])))
          · exact Or.inr (Or.inr (Or.inl hb))
          · exact Or.inr (Or.inl (by rw [hb, add_assoc, ht2, add_zero]))
          · exact Or.inl (by rw [hb, ht2])
      have hwalk : ∀ {a b : A} (q : (cayley S).Walk a b),
          (a = 0 ∨ a = s ∨ a = s + t ∨ a = t) → (b = 0 ∨ b = s ∨ b = s + t ∨ b = t) := by
        intro a b q
        induction q with
        | nil => exact id
        | cons hab _ ih => intro ha; exact ih (hstep ha hab)
      exact hwalk p (Or.inl rfl)
    have h0s : (cayley S).Adj (0 : A) s := by rw [cayley_adj_iff S h0 hneg]; simpa using hs
    have hsst : (cayley S).Adj s (s + t) := by rw [cayley_adj_iff S h0 hneg]; simpa using ht
    have hstt : (cayley S).Adj (s + t) t := by
      rw [cayley_adj_iff S h0 hneg]
      have : t - (s + t) = -s := by abel
      rw [this, ← hinv]; exact hs
    have ht0' : (cayley S).Adj t (0 : A) := by
      rw [cayley_adj_iff S h0 hneg]
      simpa [hnt] using ht
    let cyc : (cayley S).Walk (0 : A) (0 : A) :=
      Walk.cons h0s (Walk.cons hsst (Walk.cons hstt (Walk.cons ht0' Walk.nil)))
    have hcyc_tail : cyc.support.tail = [s, s + t, t, 0] := rfl
    have hnodup : cyc.support.tail.Nodup := by
      rw [hcyc_tail]
      simp [hst_s.symm, hts.symm, hs0, hst_t, hst0, ht0]
    have hcyc_isCycle : cyc.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, by simp [cyc], hnodup⟩
      simp [cyc, hs0, ht0, hst0, hst_t, hs0.symm, ht0.symm, hts.symm,
        hst0.symm, hst_s.symm]
    have hham : cyc.IsHamiltonianCycle := by
      refine ⟨hcyc_isCycle, ?_⟩
      intro x
      have htsup : cyc.tail.support = [s, s + t, t, 0] := rfl
      rw [htsup, List.Nodup.count (by simpa [hcyc_tail] using hnodup), if_pos]
      rcases h4 x with rfl | rfl | rfl | rfl <;> simp
    refine ⟨fun _ => 0, fun _ => cyc, fun _ => hham,
      fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    intro e he
    refine ⟨0, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (cayley S).Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
      rw [cayley_adj_iff S h0 hneg, hS_eq, Finset.mem_insert, Finset.mem_singleton] at hab
      simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      rcases hab with hba | hba
      · have hb : b = a + s := eq_add_of_sub_eq' hba
        subst hb
        rcases h4 a with rfl | rfl | rfl | rfl
        · left; simp
        · left; rw [hs2, Sym2.eq_swap]
        · right; right; left; rw [add_comm s t, add_assoc, hs2, add_zero, add_comm]
        · right; right; left; rw [add_comm, Sym2.eq_swap]
      · have hb : b = a + t := eq_add_of_sub_eq' hba
        subst hb
        rcases h4 a with rfl | rfl | rfl | rfl
        · right; right; right; simp [Sym2.eq_swap]
        · right; left; rfl
        · right; left; rw [add_assoc, ht2, add_zero, Sym2.eq_swap]
        · right; right; right; rw [ht2]
  · have hS_eq : S = {s, -s} := by
      have hsub : ({s, -s} : Finset A) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hs
        · exact hneg s hs
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hinv, hcard])).symm
    have hsurj_z : ∀ x : A, ∃ m : ℤ, m • s = x := by
      intro x
      obtain ⟨p⟩ := hconn.preconnected (0 : A) x
      have hwalk : ∀ {a b : A} (q : (cayley S).Walk a b),
          (∃ m : ℤ, m • s = a) → ∃ m : ℤ, m • s = b := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons u v _ huv _ ih =>
          rintro ⟨m, rfl⟩
          rw [cayley_adj_iff S h0 hneg, hS_eq, Finset.mem_insert, Finset.mem_singleton] at huv
          rcases huv with h1 | h2
          · refine ih ⟨m + 1, ?_⟩
            rw [add_zsmul, one_zsmul]
            exact (eq_add_of_sub_eq' h1).symm
          · refine ih ⟨m - 1, ?_⟩
            rw [sub_zsmul, one_zsmul]
            have : v = m • s + (-s) := eq_add_of_sub_eq' h2
            rw [this]
      exact hwalk p ⟨0, zero_zsmul s⟩
    let n : ℕ := addOrderOf s
    have hnpos : 0 < n := IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_of_finite s)
    have hns0 : n • s = 0 := addOrderOf_nsmul_eq_zero s
    have hinj : ∀ i j : ℕ, i < n → j < n → i • s = j • s → i = j := by
      intro i j hi hj hEq
      have h1 : (i : ZMod n) = (j : ZMod n) := by
        rcases le_total i j with hij | hji
        · have hsub : (j - i) • s = 0 := by
            have hsum : (j - i) • s + i • s = j • s := by
              rw [← add_nsmul, Nat.sub_add_cancel hij]
            have : (j - i) • s + i • s = 0 + i • s := by rw [hsum, zero_add, hEq]
            exact add_right_cancel this
          have hdvd : n ∣ (j - i) := addOrderOf_dvd_of_nsmul_eq_zero hsub
          have : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          have : i = j := by omega
          rw [this]
        · have hsub : (i - j) • s = 0 := by
            have hsum : (i - j) • s + j • s = i • s := by
              rw [← add_nsmul, Nat.sub_add_cancel hji]
            have : (i - j) • s + j • s = 0 + j • s := by rw [hsum, zero_add, hEq]
            exact add_right_cancel this
          have hdvd : n ∣ (i - j) := addOrderOf_dvd_of_nsmul_eq_zero hsub
          have : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          have : i = j := by omega
          rw [this]
      have hval := congrArg ZMod.val h1
      have : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hval
    have hsurj_n : ∀ x : A, ∃ j < n, j • s = x := by
      intro x
      obtain ⟨m, rfl⟩ := hsurj_z x
      let r : ℕ := (m % (n : ℤ)).toNat
      have hmod_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
      have hmod_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
      have hr_lt : r < n := by omega
      have hr_cast : (r : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      refine ⟨r, hr_lt, ?_⟩
      have hdiv : m = (m / (n : ℤ)) * (n : ℤ) + (r : ℤ) := by
        rw [hr_cast, mul_comm]; exact (Int.mul_ediv_add_emod m (n : ℤ)).symm
      rw [hdiv, add_zsmul, mul_zsmul, natCast_zsmul, hns0, zsmul_zero, zero_add, natCast_zsmul]
    have hcard_n : n = Fintype.card A := by
      let f : Fin n → A := fun j => j.val • s
      have hfinj : Function.Injective f := fun a b h => Fin.ext (hinj a.val b.val a.isLt b.isLt h)
      have hfsurj : Function.Surjective f := fun x => by
        obtain ⟨j, hj, rfl⟩ := hsurj_n x
        exact ⟨⟨j, hj⟩, rfl⟩
      have := Fintype.card_of_bijective ⟨hfinj, hfsurj⟩
      simpa using this
    have hn3 : 3 ≤ n := by omega
    obtain ⟨p, hplen, hpsup, hpedges⟩ := walk_from_zero S s hs h0 hneg (n - 1)
    have hlast : (cayley S).Adj ((n - 1) • s) (0 : A) := by
      rw [cayley_adj_iff S h0 hneg]
      have hdiff : (0 : A) - (n - 1) • s = s := by
        have h1 : (n - 1) • s + s = 0 := by
          rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ n), hns0]
        exact sub_eq_of_eq_add' (by simpa [add_comm] using h1.symm)
      rwa [hdiff]
    let cyc : (cayley S).Walk (0 : A) (0 : A) := p.concat hlast
    have hsup_cyc : cyc.support = ((List.range n).map (fun j => j • s)) ++ [0] := by
      rw [Walk.support_concat, hpsup, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have htail_cyc : cyc.support.tail = ((List.range (n - 1)).map (fun j => (j + 1) • s)) ++ [0] := by
      have hr : List.range n = 0 :: (List.range (n - 1)).map (· + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [List.range_succ_eq_map]
      rw [hsup_cyc, hr]
      simp [List.map_map, Function.comp_def]
    have hnodup_tail : cyc.support.tail.Nodup := by
      rw [htail_cyc, List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hEq
        rw [List.mem_range] at ha hb
        have := hinj (a + 1) (b + 1) (by omega) (by omega) hEq
        omega
      · intro x hx y hy
        rw [List.mem_singleton] at hy; subst hy
        rw [List.mem_map] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [List.mem_range] at hj
        intro hEq
        have := hinj (j + 1) 0 (by omega) hnpos (by simpa using hEq)
        omega
    have hlen_cyc : cyc.length = n := by
      rw [Walk.length_concat, hplen]; omega
    have hedges_cyc : cyc.edges =
        ((List.range (n - 1)).map (fun j => s(j • s, (j + 1) • s))) ++ [s((n - 1) • s, (0 : A))] := by
      rw [Walk.edges_concat, List.concat_eq_append, hpedges]
    have hedges_nodup : cyc.edges.Nodup := by
      rw [hedges_cyc, List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hEq
        rw [List.mem_range] at ha hb
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hinj a b (by omega) (by omega) h1
        · have ha' := hinj a (b + 1) (by omega) (by omega) h1
          have hb' := hinj (a + 1) b (by omega) (by omega) h2
          omega
      · intro e1 he1 e2 he2
        rw [List.mem_singleton] at he2; subst he2
        rw [List.mem_map] at he1
        obtain ⟨j, hj, rfl⟩ := he1
        rw [List.mem_range] at hj
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have := hinj j (n - 1) (by omega) (by omega) h1
          omega
        · have h1' := hinj j 0 (by omega) hnpos (by simpa using h1)
          have h2' := hinj (j + 1) (n - 1) (by omega) (by omega) h2
          omega
    have hcyc_ne_nil : cyc ≠ Walk.nil := by
      intro hnil
      have := congrArg Walk.length hnil
      simp [hlen_cyc] at this
      omega
    have hcyc_isCycle : cyc.IsCycle :=
      (Walk.isCycle_def cyc).mpr ⟨⟨hedges_nodup⟩, hcyc_ne_nil, hnodup_tail⟩
    have htail_sup : cyc.tail.support = cyc.support.tail := by
      cases h : cyc with
      | nil => exact absurd h hcyc_ne_nil
      | cons _ _ => simp [Walk.tail_cons, Walk.support_copy, Walk.support_cons]
    have hham : cyc.IsHamiltonianCycle := by
      refine ⟨hcyc_isCycle, ?_⟩
      intro x
      rw [htail_sup, List.Nodup.count hnodup_tail, if_pos]
      obtain ⟨j, hj, rfl⟩ := hsurj_n x
      rw [htail_cyc, List.mem_append, List.mem_singleton, List.mem_map]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Or.inr (zero_nsmul s)
      · exact Or.inl ⟨j - 1, List.mem_range.mpr (by omega), by
          rw [Nat.sub_add_cancel hjpos]⟩
    have hpedges_mem : ∀ j < n - 1, s(j • s, (j + 1) • s) ∈ p.edges := by
      intro j hj
      rw [hpedges, List.mem_map]
      exact ⟨j, List.mem_range.mpr hj, rfl⟩
    refine ⟨fun _ => 0, fun _ => cyc, fun _ => hham,
      fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    intro e he
    refine ⟨0, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (cayley S).Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
      rw [cayley_adj_iff S h0 hneg, hS_eq, Finset.mem_insert, Finset.mem_singleton] at hab
      obtain ⟨j, hj, rfl⟩ := hsurj_n a
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rcases hab with h1 | h2
      · have hb : b = j • s + s := eq_add_of_sub_eq' h1
        rw [hb, ← succ_nsmul]
        by_cases hjlast : j = n - 1
        · subst hjlast
          right
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hns0]
        · left
          exact hpedges_mem j (by omega)
      · have hb : b + s = j • s := by
          have : b = j • s + (-s) := eq_add_of_sub_eq' h2
          rw [this, add_assoc, neg_add_cancel, add_zero]
        by_cases hj0 : j = 0
        · subst hj0
          have hb_eq : b = (n - 1) • s := by
            have h1 : (n - 1) • s + s = 0 := by
              rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ n), hns0]
            have hb0 : b + s = 0 := by simpa using hb
            exact add_right_cancel (hb0.trans h1.symm)
          right
          rw [hb_eq, zero_nsmul, Sym2.eq_swap]
        · have hb_eq : b = (j - 1) • s := by
            have h1 : (j - 1) • s + s = j • s := by
              rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ j)]
            exact add_right_cancel (hb.trans h1.symm)
          left
          rw [hb_eq, Sym2.eq_swap]
          have hstep := hpedges_mem (j - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hstep

/-- `4`-regular and `6`-regular connected Cayley graphs of finite abelian groups (`2 ≤ k ≤ 3`,
`|A| ≥ 2k + 1`) admit a Hamilton decomposition. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    2 ≤ k → k ≤ 3 → 2 * k + 1 ≤ Fintype.card A →
      (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
        (cayley S).Connected →
          ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
            (∀ i, (c i).IsHamiltonianCycle) ∧
            (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
            (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

/-- Higher-valence (`k ≥ 4`, `|A| ≥ 2k + 1`) connected Cayley graphs of finite abelian groups
admit a Hamilton decomposition. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    4 ≤ k → 2 * k + 1 ≤ Fintype.card A →
      (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
        (cayley S).Connected →
          ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
            (∀ i, (c i).IsHamiltonianCycle) ∧
            (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
            (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

theorem main : H1 → H2 → type_of% @OMA.S_alspach_hamilton_decomposition_abelian_cayley.main := by
  intro h1 h2 A _ _ _ S k hk h0 hneg hcard hconn
  have hA := card_ge_two_mul_add_one S k h0 hcard
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact k_eq_one_case S h0 hneg (by omega) hconn
  · by_cases hk3 : k ≤ 3
    · exact h1 A S k hk2 hk3 hA h0 hneg hcard hconn
    · exact h2 A S k (by omega) hA h0 hneg hcard hconn

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R3
