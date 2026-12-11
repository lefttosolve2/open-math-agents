import OMAStatements.S_mo_309940
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup

namespace OMA.Proof_mo_309940

open OMA.S_mo_309940

private lemma pieceFactorBound {α : Type*} (ps : List (List α)) (m : ℕ)
    (hne : ps ≠ []) (h : ∀ x ∈ ps, 5 * x.length < m) :
    5 * ps.flatten.length < ps.length * m := by
  induction ps with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    by_cases ht : t = []
    · subst t
      simpa using ha
    · have htail := ih ht (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega

private lemma part1 :
    ∀ (S : Type) (R : List (List (S × Bool))) (Λ p q : ℕ),
      0 < Λ → 0 < q → 5 * p < q →
      (∀ r ∈ R, Λ ≤ r.length) →
      (∀ x : List (S × Bool), IsPiece R x → q * x.length ≤ p * Λ) →
      (∀ r ∈ R, ∀ x : List (S × Bool), IsPiece R x → 5 * x.length < r.length) ∧
      (∀ r ∈ R, ∀ ps : List (List (S × Bool)),
        (∀ x ∈ ps, IsPiece R x) → ps.flatten = r → 6 ≤ ps.length) := by
  intro S R Λ p q hΛ _ hpq hR hP
  have hpiece (r) (hr : r ∈ R) (x) (hx : IsPiece R x) : 5 * x.length < r.length := by
    have hmul : q * (5 * x.length) < q * Λ := by
      calc
        q * (5 * x.length) = 5 * (q * x.length) := by ac_rfl
        _ ≤ 5 * (p * Λ) := Nat.mul_le_mul_left 5 (hP x hx)
        _ = (5 * p) * Λ := by rw [Nat.mul_assoc]
        _ < q * Λ := Nat.mul_lt_mul_of_pos_right hpq hΛ
    exact (Nat.lt_of_mul_lt_mul_left hmul).trans_le (hR r hr)
  refine ⟨hpiece, ?_⟩
  intro r hr ps hps hflat
  have hne : ps ≠ [] := by
    rintro rfl
    have := hR r hr
    simp at hflat
    subst r
    simp at this
    omega
  have hbound := pieceFactorBound ps r.length hne (fun x hx => hpiece r hr x (hps x hx))
  rw [hflat] at hbound
  by_contra h
  have hle : ps.length ≤ 5 := by omega
  exact (not_le_of_gt hbound) (Nat.mul_le_mul_right r.length hle)

private lemma part2 :
    ∀ (ι : Type) (F : Finset ι) (V E : ℕ) (deg : ι → ℕ),
      (V : ℤ) - (E : ℤ) + (F.card : ℤ) = 2 →
      3 * V ≤ 2 * E →
      ∑ f ∈ F, deg f = 2 * E →
      (12 : ℤ) ≤ ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) ∧
      ∃ f ∈ F, deg f ≤ 5 := by
  intro ι F V E deg hEuler hV hdeg
  have hdegZ : (∑ f ∈ F, (deg f : ℤ)) = 2 * (E : ℤ) := by exact_mod_cast hdeg
  have hsum : ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) = (F.card : ℤ) * 6 - 2 * (E : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hdegZ]
  have hVZ : 3 * (V : ℤ) ≤ 2 * (E : ℤ) := by exact_mod_cast hV
  have hge : (12 : ℤ) ≤ ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) := by
    rw [hsum]
    omega
  refine ⟨hge, ?_⟩
  by_contra h
  have hnonpos : ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro f hf
    have hlarge : 5 < deg f := lt_of_not_ge (fun hd => h ⟨f, hf, hd⟩)
    omega
  omega

private lemma mapInjOfNodup {α β : Type*} (f : α → β) (l : List α)
    (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with hax | hax <;> rcases List.mem_cons.mp hb with hbx | hbx
    · exact hax.trans hbx.symm
    · rw [hax] at he
      exact (h.1 (he ▸ List.mem_map_of_mem hbx)).elim
    · rw [hbx] at he
      exact (h.1 (he.symm ▸ List.mem_map_of_mem hax)).elim
    · exact ih h.2 hax hbx

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma suffixPairsNodup :
    ((symmetrized dodecaRelators).map (fun w => w.reverse.take 2)).Nodup := by decide

private lemma piecesShort (x : List (Fin 30 × Bool)) (hx : IsPiece dodecaRelators x) :
    5 * x.length ≤ 5 := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hne, hs₁, hs₂⟩ := hx
  by_contra hgt
  have hx2 : 2 ≤ x.length := by omega
  have htake (w : List (Fin 30 × Bool)) (hs : x <:+ w) :
      w.reverse.take 2 = x.reverse.take 2 := by
    obtain ⟨t, rfl⟩ := hs
    rw [List.reverse_append, List.take_append_of_le_length (by simpa using hx2)]
  exact hne (mapInjOfNodup _ _ suffixPairsNodup hw₁ hw₂
    ((htake w₁ hs₁).trans (htake w₂ hs₂).symm))

private lemma pieceExists :
    ∃ x : List (Fin 30 × Bool), IsPiece dodecaRelators x ∧ x.length = 1 := by
  refine ⟨[(0, true)], ⟨[(3, true), (5, true), (7, true), (1, false), (0, true)],
    [(4, true), (12, true), (10, false), (2, false), (0, true)],
    by decide, by decide, by decide,
    ⟨[(3, true), (5, true), (7, true), (1, false)], rfl⟩,
    ⟨[(4, true), (12, true), (10, false), (2, false)], rfl⟩⟩, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma boundaryZero :
    ∀ e : Fin 30, cellularBoundary₂ dodecaRelators (fun _ => 1) e = 0 := by decide

private def relatorConditions (r : List (Fin 30 × Bool)) : Prop :=
  r.length = 5 ∧ r.Nodup ∧
    (∀ i : Fin (r.length - 1),
      r[i.val]'(by have := i.isLt; omega) ≠
        invLetter (r[i.val + 1]'(by have := i.isLt; omega))) ∧
    r.getLast? ≠ r.head?.map invLetter ∧
    ∀ i : Fin r.length,
      (directedEndpoints r[i.val]).2 =
        (directedEndpoints (r[(i.val + 1) % r.length]'(Nat.mod_lt _ (by have := i.isLt; omega)))).1

private instance (r : List (Fin 30 × Bool)) : Decidable (relatorConditions r) := by
  unfold relatorConditions
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma allRelators : (dodecaRelators.all fun r => decide (relatorConditions r)) = true := by
  decide

private lemma relatorSpec (r : List (Fin 30 × Bool)) (hr : r ∈ dodecaRelators) :
    (r.length = 5 ∧ IsCyclicallyReduced r ∧ ¬ IsProperPower r) ∧ IsClosedDodecaCycle r := by
  have hc : relatorConditions r := of_decide_eq_true (List.all_eq_true.mp allRelators r hr)
  obtain ⟨hlen, hnodup, hadj, hend, hcycle⟩ := hc
  refine ⟨⟨hlen, ⟨?_, ?_⟩, ?_⟩, ⟨by omega, fun i hi => hcycle ⟨i, hi⟩⟩⟩
  · intro i hi
    exact hadj ⟨i, by omega⟩
  · intro h
    have hl : r.length - 1 < r.length := by omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl,
      List.head?_eq_getElem?, List.getElem?_eq_getElem h, Option.map_some] at hend
    exact fun he => hend (congrArg some he)
  · rintro ⟨u, k, hk, hflat⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
    cases u with
    | nil =>
      simp at hflat
      simp [hflat] at hlen
    | cons a t =>
      rw [hflat] at hnodup
      simp [List.replicate_succ] at hnodup

end OMA.Proof_mo_309940

open OMA.S_mo_309940 OMA.Proof_mo_309940 in
theorem OMA.solution : type_of% @OMA.S_mo_309940.main := by
  exact ⟨part1, part2, rfl, fun r hr => (relatorSpec r hr).1, piecesShort, pieceExists,
    funext boundaryZero, fun r hr => (relatorSpec r hr).2⟩
