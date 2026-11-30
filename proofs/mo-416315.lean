import OMAStatements.S_mo_416315
import Mathlib

/-! Proof. Let `m` be the multiset with `α i` copies of `i` for `2 ≤ i ≤ n`, and `C` the set of
permutations of `Fin n` of cycle type `m`. By `Equiv.Perm.card_of_cycleType_mul_eq`,
`#C * ∏_{i ≤ n} (i ^ α i * (α i)!) = n!`. Every `g ∈ C` has order `L = lcm m`, the lcm in the
statement. Group `C` by the cyclic subgroup `⟨g⟩`: the fibre of `⟨g⟩` is exactly the set of
generators of `⟨g⟩`, because a power `g ^ k` with `k` coprime to `L` has the same cycle type as
`g` (each cycle factor stays a cycle of the same length). A cyclic group of order `L` has `φ(L)`
generators, so `φ(L) ∣ #C`, and the claim follows. -/

namespace OMA.P_mo_416315
open Equiv Equiv.Perm Finset

section Pow
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma list_prod_pow_of_disjoint : ∀ (l : List (Perm α)), l.Pairwise Perm.Disjoint → ∀ k : ℕ,
    (l.map (· ^ k)).prod = l.prod ^ k
  | [], _, k => by simp
  | c :: l, h, k => by
    rw [List.pairwise_cons] at h
    have hc : Commute c l.prod :=
      Commute.list_prod_right _ _ fun d hd => (h.1 d hd).commute
    rw [List.map_cons, List.prod_cons, List.prod_cons, list_prod_pow_of_disjoint l h.2 k,
      hc.mul_pow]

lemma cycleType_pow_coprime (σ : Perm α) (k : ℕ) (hk : Nat.Coprime k (orderOf σ)) :
    (σ ^ k).cycleType = σ.cycleType := by
  obtain ⟨l, hl1, hl2, hl3⟩ := (truncCycleFactors σ).out
  have hct := cycleType_eq l hl1 hl2 hl3
  have hord : ∀ c ∈ l, Nat.Coprime k (orderOf c) := by
    intro c hc
    have hmem : (c.support.card) ∈ σ.cycleType := by
      rw [hct]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [(hl2 c hc).orderOf]
    exact hk.coprime_dvd_right (dvd_of_mem_cycleType hmem)
  have hcyc : ∀ c ∈ l.map (· ^ k), c.IsCycle := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (hord d hd)
    refine IsCycle.of_pow (n := j) (by rw [hj]; exact hl2 d hd) ?_
    rw [hj]; exact support_pow_le d k
  have hdisj : (l.map (· ^ k)).Pairwise Perm.Disjoint :=
    List.pairwise_map.mpr (hl3.imp fun h => h.pow_disjoint_pow k k)
  rw [cycleType_eq (l.map (· ^ k)) (by rw [list_prod_pow_of_disjoint l hl3 k, hl1]) hcyc hdisj,
    hct, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_apply, support_pow_coprime (hord c hc)]

end Pow

/-! ### Divisibility of the class size by `φ(L)` -/

section Class
open scoped Classical
variable {n : ℕ}

lemma fiber_card (m : Multiset ℕ) (g : Perm (Fin n)) (hg : g.cycleType = m) :
    #((univ : Finset (Perm (Fin n))).filter
      (fun h => h.cycleType = m ∧ Subgroup.zpowers h = Subgroup.zpowers g)) =
      Nat.totient (orderOf g) := by
  have hset : (univ : Finset (Perm (Fin n))).filter
      (fun h => h.cycleType = m ∧ Subgroup.zpowers h = Subgroup.zpowers g) =
      ((univ : Finset (Subgroup.zpowers g)).filter (fun x => orderOf x = orderOf g)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm, hz⟩
      have hmem : h ∈ Subgroup.zpowers g := hz ▸ Subgroup.mem_zpowers h
      refine ⟨⟨h, hmem⟩, ?_, rfl⟩
      rw [Subgroup.orderOf_mk, ← lcm_cycleType, ← lcm_cycleType, hm, hg]
    · rintro ⟨⟨x, hx⟩, hord, rfl⟩
      rw [Subgroup.orderOf_mk] at hord
      obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hx
      have hpos := orderOf_pos g
      have hcop : Nat.Coprime k (orderOf g) := by
        rw [orderOf_pow g] at hord
        have := (Nat.div_eq_self.mp hord).resolve_left hpos.ne'
        rw [Nat.Coprime, Nat.gcd_comm]; exact this
      refine ⟨by rw [cycleType_pow_coprime g k hcop, hg], ?_⟩
      apply le_antisymm
      · exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) k)
      · obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime hcop
        refine Subgroup.zpowers_le.mpr ?_
        have hm := Subgroup.pow_mem _ (Subgroup.mem_zpowers (g ^ k)) j
        rw [hj] at hm; exact hm
  rw [hset, card_map]
  have := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers g) (d := orderOf g)
    (by rw [Fintype.card_zpowers])
  convert this using 2

lemma totient_dvd_card (m : Multiset ℕ) :
    Nat.totient m.lcm ∣ #((univ : Finset (Perm (Fin n))).filter (fun g => g.cycleType = m)) := by
  set C := (univ : Finset (Perm (Fin n))).filter (fun g => g.cycleType = m) with hC
  rw [card_eq_sum_card_image (fun g => Subgroup.zpowers g) C]
  refine Finset.dvd_sum fun H hH => ?_
  obtain ⟨g, hgC, rfl⟩ := mem_image.mp hH
  have hg : g.cycleType = m := (mem_filter.mp hgC).2
  have hf : #({a ∈ C | Subgroup.zpowers a = Subgroup.zpowers g}) = Nat.totient (orderOf g) := by
    rw [← fiber_card m g hg]
    congr 1
    ext h
    simp [hC]
  rw [hf, ← lcm_cycleType, hg]

end Class

theorem result : type_of% @OMA.S_mo_416315.main := by
  classical
  intro n α hsum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set m : Multiset ℕ := ∑ i ∈ Icc 2 n, Multiset.replicate (α i) i with hmdef
  have hIcc : Icc 1 n = insert 1 (Icc 2 n) := by ext x; simp only [mem_insert, mem_Icc]; omega
  have h1 : (1 : ℕ) ∉ Icc 2 n := by simp
  have hsum2 : α 1 + ∑ i ∈ Icc 2 n, i * α i = n := by
    rw [hIcc, sum_insert h1, one_mul] at hsum; exact hsum
  have hmsum : m.sum = ∑ i ∈ Icc 2 n, i * α i := by
    rw [hmdef, Multiset.sum_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hm2 : ∀ a ∈ m, 2 ≤ a := by
    intro a ha
    rw [hmdef, Multiset.mem_sum] at ha
    obtain ⟨i, hi, ha⟩ := ha
    rw [Multiset.mem_replicate] at ha
    rw [ha.2]; exact (mem_Icc.mp hi).1
  have hcount : ∀ a, Multiset.count a m = if a ∈ Icc 2 n then α a else 0 := by
    intro a
    rw [hmdef, Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [sum_ite_eq']
  have htoF : m.toFinset = (Icc 2 n).filter (fun i => α i ≠ 0) := by
    ext a
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount, mem_filter]
    split_ifs with h <;> simp [h, Nat.pos_iff_ne_zero]
  have hcard := card_of_cycleType_mul_eq (α := Fin n) m
  rw [if_pos ⟨by rw [Fintype.card_fin, hmsum]; omega, hm2⟩, Fintype.card_fin] at hcard
  have hprod : (n - m.sum).factorial * m.prod * ∏ a ∈ m.toFinset, (Multiset.count a m).factorial =
      ∏ i ∈ Icc 1 n, (i ^ α i * (α i).factorial) := by
    have e1 : n - m.sum = α 1 := by rw [hmsum]; omega
    have e2 : m.prod = ∏ i ∈ Icc 2 n, i ^ α i := by
      rw [hmdef, Multiset.prod_sum]
      exact prod_congr rfl fun i _ => Multiset.prod_replicate _ _
    have e3 : ∏ a ∈ m.toFinset, (Multiset.count a m).factorial = ∏ a ∈ Icc 2 n, (α a).factorial := by
      rw [htoF]
      refine prod_subset (filter_subset _ _) ?_ |>.trans ?_
      · intro a ha hna
        rw [mem_filter] at hna
        have : α a = 0 := by by_contra h; exact hna ⟨ha, h⟩
        rw [hcount, if_pos ha, this]; rfl
      · exact prod_congr rfl fun a ha => by rw [hcount, if_pos ha]
    rw [e1, e2, e3, hIcc, prod_insert h1, one_pow, one_mul, prod_mul_distrib]
    ring
  have hL : ((Icc 1 n).filter (fun i => α i ≠ 0)).lcm id = m.lcm := by
    have hm : m.lcm = m.toFinset.lcm id := by
      rw [Finset.lcm_def, Multiset.map_id, Multiset.toFinset_val, Multiset.lcm_dedup]
    rw [hm, htoF, hIcc, filter_insert]
    split_ifs
    · rw [lcm_insert, id, lcm_one_left, normalize_eq]
    · rfl
  rw [hL, ← hprod, ← hcard]
  exact Nat.mul_dvd_mul_right (totient_dvd_card m) _

end OMA.P_mo_416315

theorem OMA.solution : type_of% @OMA.S_mo_416315.main := OMA.P_mo_416315.result
