import A24Finite
import A24Shape

/-! Valuation accounting for each exact component removed by the finite search. -/
namespace Erdos1052.Fifth73.Search

private theorem lookup_without (s : Exponents) {q p : ℕ} (ne : q ≠ p) :
    (s.filter (fun x => x.1 != p)).lookup q = s.lookup q := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r,e⟩ := x
    by_cases rp : r=p
    · subst r; simp [ih,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    · simp [rp,ih,List.lookup_cons]

theorem get_bump (s : Exponents) (p q : ℕ) :
    get (bump s p) q = get s q + (if p=q then 1 else 0) := by
  by_cases eq : p=q
  · subst p; simp [get,bump]
  · simp [get,bump,List.lookup_cons,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq),
      lookup_without s (Ne.symm eq)]

private theorem get_fold_bump (ps : List ℕ) (s : Exponents) (q : ℕ) :
    get (ps.foldl bump s) q = get s q + ps.count q := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih,get_bump,List.count_cons]
    by_cases eq : p=q <;> simp [eq] <;> omega

theorem get_supplyFrom (s : Exponents) (m q : ℕ) (odd : q ≠ 2) :
    get (supplyFrom s m) q = get s q + m.factorization q := by
  rw [supplyFrom,get_fold_bump,List.count_filter]
  · rw [Nat.primeFactorsList_count_eq]
  · exact bne_iff_ne.mpr odd

def supplyInvariant (n : ℕ) (R : Finset ℕ) (s : State) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → get s.supplied q +
    (∑ p ∈ R, (powerAt n p+1).factorization q) ≤ n.factorization q

theorem supply_erase {n p e : ℕ} {R : Finset ℕ} {s : State} (h : supplyInvariant n R s)
    (hp : p ∈ R) (he : n.factorization p = e) (after : ℕ) :
    supplyInvariant n (R.erase p) (setExact s p e after) := by
  intro q pq q2
  have bound := h q pq q2
  rw [← Finset.sum_erase_add _ _ hp] at bound
  simp only [setExact,get_supplyFrom _ _ _ q2]
  simp only [powerAt,he] at bound ⊢
  omega

theorem remaining_allowed_mod {n p : ℕ} (c : Case n) {R : Finset ℕ} {s : State}
    (inv : supplyInvariant n R s) (hp : p ∈ R) (hm : p ∈ remaining n) :
    allowedMod s (powerAt n p) = true := by
  by_cases mod : powerAt n p % 5 = 4
  · have bound := inv 5 (by decide) (by decide)
    have e5 := (forced_core c.perfect c.binary c.fifth c.oddCount).2 5 (by decide)
    rw [e5] at bound
    have dvd : 5 ∣ powerAt n p+1 := by omega
    have mem := Nat.mem_primeFactors.mpr
      ⟨(by decide : Nat.Prime 5),dvd,(Nat.succ_ne_zero _)⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at mem
    rw [← Finset.sum_erase_add _ _ hp] at bound
    have empty : get s.supplied 5=0 := by omega
    simp [allowedMod,mod,empty,exceptional_residue c hm mod]
  · simp [allowedMod,mod]

end Erdos1052.Fifth73.Search
