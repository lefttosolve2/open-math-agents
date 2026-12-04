import OMAStatements.S_mo_459063
import Mathlib

namespace OMA.X_mo_459063

open OMA.S_mo_459063 Finset Multiset

private theorem repr_exists (d : ℕ) (hd : 2 ≤ d) :
    ∃ b k : ℕ, IsPrimitiveBase b ∧ 0 < k ∧ b ^ k = d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : IsPrimitiveBase d
    · exact ⟨d, 1, h, by decide, pow_one _⟩
    · have hn : ¬ ∀ a k : ℕ, 2 ≤ a → 2 ≤ k → a ^ k ≠ d := fun hc => h ⟨hd, hc⟩
      push Not at hn
      obtain ⟨a, k, ha, hk, he⟩ := hn
      have hlt : a < d := by
        have hp : a ^ 1 < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
        simpa [he] using hp
      obtain ⟨b, j, hb, hj, he'⟩ := ih a hlt ha
      exact ⟨b, j * k, hb, by positivity, by rw [pow_mul, he', he]⟩

private theorem repr_unique {a b i j : ℕ} (ha : IsPrimitiveBase a) (hb : IsPrimitiveBase b)
    (hi : 0 < i) (hj : 0 < j) (h : a ^ i = b ^ j) : a = b ∧ i = j := by
  obtain ⟨c, hcA, hcB⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi.ne') h
  have hc : 2 ≤ c := by
    by_contra! hn
    have hle : c ^ (j / i.gcd j) ≤ 1 ^ (j / i.gcd j) :=
      Nat.pow_le_pow_left (by omega) _
    rw [← hcA, one_pow] at hle
    have := ha.1
    omega
  have hJ : j / i.gcd j = 1 := by
    have hpos : 0 < j / i.gcd j := Nat.div_pos (Nat.gcd_le_right i hj) (Nat.gcd_pos_of_pos_left j hi)
    by_contra hn
    exact ha.2 c _ hc (by omega) hcA.symm
  have hI : i / i.gcd j = 1 := by
    have hpos : 0 < i / i.gcd j := Nat.div_pos (Nat.gcd_le_left j hi) (Nat.gcd_pos_of_pos_left j hi)
    by_contra hn
    exact hb.2 c _ hc (by omega) hcB.symm
  have he : a = b := by
    rw [hcA, hcB, hJ, hI]
  exact ⟨he, Nat.pow_right_injective ha.1 (h.trans (congrArg (· ^ j) he.symm))⟩

noncomputable def rep (d : ℕ) : ℕ × ℕ :=
  if hd : 2 ≤ d then
    ((repr_exists d hd).choose, (repr_exists d hd).choose_spec.choose)
  else (d, 1)

private theorem rep_spec {d : ℕ} (hd : 2 ≤ d) :
    IsPrimitiveBase (rep d).1 ∧ 0 < (rep d).2 ∧ (rep d).1 ^ (rep d).2 = d := by
  simpa only [rep, dif_pos hd] using (repr_exists d hd).choose_spec.choose_spec

private theorem rep_pow {b k : ℕ} (hb : IsPrimitiveBase b) (hk : 0 < k) :
    rep (b ^ k) = (b, k) := by
  have hp : 2 ≤ b ^ k := hb.1.trans (Nat.le_self_pow hk.ne' _)
  have hr := rep_spec hp
  exact Prod.ext (repr_unique hr.1 hb hr.2.1 hk hr.2.2).1
    (repr_unique hr.1 hb hr.2.1 hk hr.2.2).2

open Classical in
noncomputable def tally {m : ℕ} (b : Base m) : Multiset ℕ →+ Multiset ℕ where
  toFun s := (s.filter (fun d => (rep d).1 = b.val.val)).map (fun d => (rep d).2)
  map_zero' := by simp
  map_add' x y := by simp [Multiset.filter_add, Multiset.map_add]

open Classical in
noncomputable def rebuild {m : ℕ} (t : Base m → Multiset ℕ) : Multiset ℕ :=
  ∑ b, (t b).map (b.val.val ^ ·)

private theorem tally_single {m d : ℕ} (b : Base m) :
    tally b ({d} : Multiset ℕ) =
      if (rep d).1 = b.val.val then {(rep d).2} else 0 := by
  classical
  change (({d} : Multiset ℕ).filter (fun d => (rep d).1 = b.val.val)).map
    (fun d => (rep d).2) = _
  rw [Multiset.filter_singleton]
  by_cases h : (rep d).1 = b.val.val <;> simp [h]

private theorem tally_pos {m : ℕ} (s : Multiset ℕ) (hs : ∀ d ∈ s, 2 ≤ d) (b : Base m) :
    ∀ j ∈ tally b s, 0 < j := by
  classical
  intro j hj
  change j ∈ (s.filter (fun d => (rep d).1 = b.val.val)).map (fun d => (rep d).2) at hj
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hj
  exact (rep_spec (hs d (Multiset.mem_of_mem_filter hd))).2.1

private theorem rebuild_tally {m : ℕ} (s : Multiset ℕ)
    (hs : ∀ d ∈ s, 2 ≤ d ∧ d ≤ m) : rebuild (fun b : Base m => tally b s) = s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [rebuild]
  | cons d s ih =>
    have hd := hs d (Multiset.mem_cons_self _ _)
    have hr := rep_spec hd.1
    have hd' : (rep d).1 ^ (rep d).2 ≤ m := hr.2.2.trans_le hd.2
    have hb : (rep d).1 ≤ m := (Nat.le_self_pow hr.2.1.ne' _).trans hd' 
    let b₀ : Base m := ⟨⟨(rep d).1, by omega⟩, hr.1⟩
    have hk (b : Base m) : (tally b ({d} : Multiset ℕ)).map (b.val.val ^ ·) =
        if b = b₀ then {d} else 0 := by
      rw [tally_single]
      by_cases he : b = b₀
      · subst b
        simp [b₀, hr.2.2]
      · have hv : (rep d).1 ≠ b.val.val :=
          fun e => he (Subtype.ext (Fin.ext e.symm))
        simp [hv, he]
    rw [← Multiset.singleton_add]
    simp only [rebuild, _root_.map_add, Multiset.map_add, Finset.sum_add_distrib, hk]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    congr 1
    exact ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)

private theorem tally_row {m : ℕ} (b c : Base m) (s : Multiset ℕ)
    (hs : ∀ j ∈ s, 0 < j) :
    tally c (s.map (b.val.val ^ ·)) = if b = c then s else 0 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    have hj := hs j (Multiset.mem_cons_self _ _)
    have hp := rep_pow b.property hj
    have htail := ih (fun d hd => hs d (Multiset.mem_cons_of_mem hd))
    rw [← Multiset.singleton_add]
    simp only [Multiset.map_add, _root_.map_add, Multiset.map_singleton, tally_single, hp, htail]
    have he : b.val.val = c.val.val ↔ b = c :=
      ⟨fun h => Subtype.ext (Fin.ext h), fun h => congrArg (fun b : Base m => b.val.val) h⟩
    simp only [he]
    split <;> simp

private theorem tally_rebuild {m : ℕ} (t : Base m → Multiset ℕ)
    (ht : ∀ b j, j ∈ t b → 0 < j) (b : Base m) : tally b (rebuild t) = t b := by
  classical
  simp only [rebuild, map_sum, fun c => tally_row c b (t c) (ht c)]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

private theorem pow_prod (b : ℕ) (s : Multiset ℕ) : (s.map (b ^ ·)).prod = b ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

open Classical in
private theorem rebuild_prod {m : ℕ} (t : Base m → Multiset ℕ) :
    (rebuild t).prod = ∏ b, b.val.val ^ (t b).sum := by
  classical
  simp only [rebuild, Multiset.prod_sum, pow_prod]

open Classical in
abbrev Param (m : ℕ) := Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val

open Classical in
noncomputable def decode {m : ℕ} (p : Param m) : Factorizations m :=
  ⟨rebuild (fun b => (p.2 b).parts),
    (by
      intro d hd
      obtain ⟨b, _, hb⟩ := Multiset.mem_sum.mp hd
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hb
      exact b.property.1.trans (Nat.le_self_pow ((p.2 b).parts_pos hj).ne' _)),
    (by
      rw [rebuild_prod]
      simpa only [Nat.Partition.parts_sum] using p.1.property)⟩

private theorem decode_inj (m : ℕ) : Function.Injective (decode (m := m)) := by
  classical
  rintro ⟨e, p⟩ ⟨f, q⟩ h
  have hs : rebuild (fun b => (p b).parts) = rebuild (fun b => (q b).parts) :=
    congrArg Subtype.val h
  have he (b : Base m) : (p b).parts = (q b).parts := by
    have hh := congrArg (tally b) hs
    simpa only [tally_rebuild _ (fun a _ h => (p a).parts_pos h),
      tally_rebuild _ (fun a _ h => (q a).parts_pos h)] using hh
  have hef : e = f := by
    apply Subtype.ext
    funext b
    apply Fin.ext
    rw [← (p b).parts_sum, ← (q b).parts_sum, he]
  subst f
  congr
  funext b
  exact Nat.Partition.ext (he b)

private theorem decode_surj (m : ℕ) (hm : 1 ≤ m) :
    Function.Surjective (decode (m := m)) := by
  classical
  intro s
  have hd (d : ℕ) (h : d ∈ s.val) : 2 ≤ d ∧ d ≤ m :=
    ⟨s.property.1 d h, Nat.le_of_dvd (by omega) (s.property.2 ▸ Multiset.dvd_prod h)⟩
  let t := fun b : Base m => tally b s.val
  have ht : rebuild t = s.val := rebuild_tally s.val hd
  have hprod : ∏ b : Base m, b.val.val ^ (t b).sum = m := by
    rw [← rebuild_prod, ht, s.property.2]
  have hle (b : Base m) : (t b).sum ≤ m := by
    refine (Nat.lt_pow_self (Nat.lt_of_succ_le b.property.1)).le.trans ?_
    refine Nat.le_of_dvd (by omega) ?_
    have hdiv := Finset.dvd_prod_of_mem (fun c : Base m => c.val.val ^ (t c).sum)
      (Finset.mem_univ b)
    exact hdiv.trans (dvd_of_eq hprod)
  let e : Profiles m :=
    ⟨fun b => ⟨(t b).sum, by have := hle b; omega⟩, hprod⟩
  let p (b : Base m) : Nat.Partition (e.val b).val :=
    ⟨t b, fun h => tally_pos s.val s.property.1 b _ h, rfl⟩
  exact ⟨⟨e, p⟩, Subtype.ext ht⟩

end OMA.X_mo_459063

open OMA.X_mo_459063 OMA.S_mo_459063

theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  classical
  intro m hm
  let e : Param m ≃ Factorizations m := Equiv.ofBijective decode ⟨decode_inj m, decode_surj m hm⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  simp only [Param, Fintype.card_sigma, Fintype.card_pi]
