import OMAStatements.S_mo_314527
import Mathlib

-- Problem: Optimal Strategies for a Blind Graph Coloring Game
-- Upstream: statements/mo-314527.lean (declaration OMA.S_mo_314527.main)
-- Credit: @zhuziyu0212-blip

open OMA.S_mo_314527 Finset
open scoped BigOperators

section Helpers

lemma part1 (n k : ℕ) (hk : 0 < k) (i : Fin k) :
    Fintype.card {x : Fin n // color hk x = i} =
      n / k + if i.val < n % k then 1 else 0 := by
  let bound := n / k + if i.val < n % k then 1 else 0
  have hlt_of_quot : ∀ q : ℕ, q < bound → q * k + i.val < n := by
    intro q hq
    dsimp [bound] at hq
    have hi := i.isLt
    have hndiv : (n / k) * k + n % k = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n k
    split_ifs at hq with hrem
    · have hqle : q ≤ n / k := by omega
      have h1 : q * k ≤ (n / k) * k := Nat.mul_le_mul_right k hqle
      omega
    · have hqle : q + 1 ≤ n / k := by omega
      have h1 : q * k + k ≤ (n / k) * k := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hqle
      omega
  have hquot_of_lt : ∀ x : Fin n, x.val % k = i.val → x.val / k < bound := by
    intro x hx
    dsimp [bound]
    have hxlt := x.isLt
    have hxdiv : (x.val / k) * k + i.val = x.val := by
      rw [← hx, Nat.mul_comm]; exact Nat.div_add_mod x.val k
    have hndiv : (n / k) * k + n % k = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n k
    split_ifs with hrem
    · by_contra! hge
      have h1 : (n / k) * k + k ≤ (x.val / k) * k := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hge
      have hrem_lt : n % k < k := Nat.mod_lt n hk
      omega
    · by_contra! hge
      have h1 : (n / k) * k ≤ (x.val / k) * k := Nat.mul_le_mul_right k hge
      omega
  have e : {x : Fin n // color hk x = i} ≃ Fin bound := {
    toFun := fun x => ⟨x.1.val / k, hquot_of_lt x.1 (congrArg Fin.val x.2)⟩
    invFun := fun q => ⟨⟨q.val * k + i.val, hlt_of_quot q.val q.isLt⟩, by
      ext
      dsimp [color]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]⟩
    left_inv := by
      rintro ⟨x, hx⟩
      have hxv : x.val % k = i.val := congrArg Fin.val hx
      apply Subtype.ext
      apply Fin.ext
      dsimp
      rw [← hxv, Nat.mul_comm]
      exact Nat.div_add_mod x.val k
    right_inv := by
      intro q
      apply Fin.ext
      dsimp
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero]
  }
  simpa [bound] using Fintype.card_congr e

lemma card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  have hdiag : Fintype.card {e : Sym2 (Fin n) // e.IsDiag} = n := by
    have e : Fin n ≃ {e : Sym2 (Fin n) // e.IsDiag} := {
      toFun := fun x => ⟨Sym2.diag x, Sym2.diag_isDiag x⟩
      invFun := fun d => d.1.out.1
      left_inv := fun x => by
        have hmem := Sym2.out_fst_mem (Sym2.diag x)
        simpa [Sym2.diag] using hmem
      right_inv := by
        rintro ⟨e, he⟩
        apply Subtype.ext
        rcases e with ⟨a, b⟩
        obtain rfl : a = b := Sym2.mk_isDiag_iff.mp he
        have hmem := Sym2.out_fst_mem s(a, a)
        have ha : s(a, a).out.1 = a := by simpa using hmem
        simp [Sym2.diag, ha]
    }
    simpa using (Fintype.card_congr e).symm
  have hcompl := Fintype.card_subtype_compl (α := Sym2 (Fin n)) (fun e => e.IsDiag)
  rw [Sym2.card, Fintype.card_fin, hdiag] at hcompl
  have hchoose : (n + 1).choose 2 - n = n.choose 2 := by
    have hc : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    rw [Nat.choose_one_right] at hc
    omega
  simpa [Pair, hchoose] using hcompl

lemma relabelPair_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : Pair n) :
    relabelPair (σ * τ) p = relabelPair σ (relabelPair τ p) := by
  apply Subtype.ext
  dsimp [relabelPair, Equiv.Perm.mul_def]
  rw [Sym2.map_map]

lemma relabelPair_one {n : ℕ} (p : Pair n) :
    relabelPair (1 : Equiv.Perm (Fin n)) p = p := by
  apply Subtype.ext
  rcases p with ⟨⟨a, b⟩, _⟩
  rfl

lemma exists_perm_pair {n : ℕ} (p q : Pair n) :
    ∃ σ : Equiv.Perm (Fin n), relabelPair σ p = q := by
  rcases p with ⟨⟨a, b⟩, hp⟩
  rcases q with ⟨⟨c, d⟩, hq⟩
  have hab : a ≠ b := fun h => hp (Sym2.mk_isDiag_iff.mpr h)
  have hcd : c ≠ d := fun h => hq (Sym2.mk_isDiag_iff.mpr h)
  let σ₁ := Equiv.swap a c
  let b1 := σ₁ b
  have hcb1 : c ≠ b1 := by
    intro h
    apply hab
    apply σ₁.injective
    have h1 : σ₁ a = c := Equiv.swap_apply_left a c
    exact (h1.trans h)
  let σ₂ := Equiv.swap b1 d
  have hσ₂c : σ₂ c = c := Equiv.swap_apply_of_ne_of_ne hcb1 hcd
  have hσ₂b1 : σ₂ b1 = d := Equiv.swap_apply_left b1 d
  refine ⟨σ₁.trans σ₂, ?_⟩
  apply Subtype.ext
  dsimp [relabelPair]
  simp [σ₁, Equiv.swap_apply_left, b1, hσ₂c, hσ₂b1]

lemma sum_relabelPair {n : ℕ} (f : Pair n → ℝ) (p : Pair n) :
    (∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p)) * (Fintype.card (Pair n) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ q : Pair n, f q := by
  have hsame : ∀ q : Pair n,
      (∑ σ : Equiv.Perm (Fin n), f (relabelPair σ q)) =
        ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p) := by
    intro q
    obtain ⟨τ, rfl⟩ := exists_perm_pair p q
    simpa [relabelPair_trans] using
      (Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (relabelPair σ p)))
  calc
    (∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p)) * (Fintype.card (Pair n) : ℝ)
      = ∑ q : Pair n, ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p) := by
          simp [mul_comm]
    _ = ∑ q : Pair n, ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ q) := by
          refine Finset.sum_congr rfl fun q _ => (hsame q).symm
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ q : Pair n, f (relabelPair σ q) := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ q : Pair n, f q := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          let eσ : Pair n ≃ Pair n := {
            toFun := relabelPair σ
            invFun := relabelPair σ⁻¹
            left_inv := fun r => by rw [← relabelPair_trans, inv_mul_cancel, relabelPair_one]
            right_inv := fun r => by rw [← relabelPair_trans, mul_inv_cancel, relabelPair_one]
          }
          exact Equiv.sum_comp eσ f
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ q : Pair n, f q := by simp

lemma expectedRevenue_eq {n : ℕ} (hn : 2 ≤ n) (A B : Pair n → ℝ) :
    expectedRevenue A B =
      ((∑ p : Pair n, A p) * (∑ q : Pair n, B q)) / (n.choose 2 : ℝ) := by
  have hcpos : 0 < n.choose 2 := Nat.choose_pos hn
  have hcr : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
  have hperm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold expectedRevenue
  rw [Finset.sum_comm]
  have hinner : ∀ p : Pair n,
      (∑ σ : Equiv.Perm (Fin n), A p * B (relabelPair σ p)) =
        A p * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∑ q : Pair n, B q) / (n.choose 2 : ℝ)) := by
    intro p
    rw [← Finset.mul_sum]
    congr 1
    have hs := sum_relabelPair B p
    rw [card_pair] at hs
    exact (eq_div_iff hcr).mpr hs
  calc
    (∑ p : Pair n, ∑ σ : Equiv.Perm (Fin n), A p * B (relabelPair σ p)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      = (∑ p : Pair n, A p * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          (∑ q : Pair n, B q) / (n.choose 2 : ℝ))) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
            congr 1
            exact Finset.sum_congr rfl fun p _ => hinner p
    _ = ((∑ p : Pair n, A p) * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          (∑ q : Pair n, B q) / (n.choose 2 : ℝ))) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
            rw [← Finset.sum_mul]
    _ = ((∑ p : Pair n, A p) * (∑ q : Pair n, B q)) / (n.choose 2 : ℝ) := by
            field_simp [hperm, hcr]

lemma sum_edgeIndicator {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ p : Pair n, edgeIndicator G p) = (G.edgeSet.ncard : ℝ) := by
  classical
  unfold edgeIndicator
  rw [Finset.sum_boole]
  congr 1
  have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hnc]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp
  · intro p₁ _ p₂ _ h
    exact Subtype.ext h
  · intro e he
    have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he'⟩, by simp [he'], rfl⟩

lemma sum_edgeRevenue {n k : ℕ} (c : Fin n → Fin k) :
    (∑ p : Pair n, edgeRevenue c p) =
      2 * (∑ p : Pair n, monoIndicator c p) - (n.choose 2 : ℝ) := by
  unfold edgeRevenue
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_pair]
  simp

lemma two_mul_sum_monoIndicator {n k : ℕ} (c : Fin n → Fin k) :
    2 * (∑ p : Pair n, monoIndicator c p) =
      (∑ i : Fin k, ((Finset.univ.filter (fun x : Fin n => c x = i)).card : ℝ) ^ 2) - (n : ℝ) := by
  let O := {x : Fin n × Fin n // x.1 ≠ x.2}
  let qmap : O → Pair n := fun x =>
    ⟨s(x.1.1, x.1.2), fun h => x.2 (Sym2.mk_isDiag_iff.mp h)⟩
  have hfib : ∀ p : Pair n, (Finset.univ.filter (fun x : O => qmap x = p)).card = 2 := by
    rintro ⟨⟨a, b⟩, hp⟩
    have hab : a ≠ b := fun h => hp (Sym2.mk_isDiag_iff.mpr h)
    let x₁ : O := ⟨(a, b), hab⟩
    let x₂ : O := ⟨(b, a), hab.symm⟩
    have hx12 : x₁ ≠ x₂ := by
      intro h
      have := congrArg (fun z : O => z.1.1) h
      exact hab this
    have hset : Finset.univ.filter (fun x : O => qmap x = ⟨s(a, b), hp⟩) = {x₁, x₂} := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      calc
        qmap ⟨(u, v), huv⟩ = ⟨s(a, b), hp⟩
          ↔ s(u, v) = s(a, b) := Subtype.ext_iff
        _ ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := Sym2.eq_iff
        _ ↔ (u, v) = (a, b) ∨ (u, v) = (b, a) := by simp [Prod.mk.injEq]
        _ ↔ (⟨(u, v), huv⟩ : O) = x₁ ∨ (⟨(u, v), huv⟩ : O) = x₂ := by
              simp [Subtype.ext_iff, x₁, x₂]
    rw [hset, Finset.card_pair hx12]
  have hdouble :
      (∑ x : O, if c x.1.1 = c x.1.2 then (1 : ℝ) else 0) =
        2 * (∑ p : Pair n, monoIndicator c p) := by
    have hval : ∀ x : O,
        (if c x.1.1 = c x.1.2 then (1 : ℝ) else 0) = monoIndicator c (qmap x) := by
      rintro ⟨⟨u, v⟩, _⟩
      dsimp [monoIndicator, qmap]
      by_cases h : c u = c v <;> simp [h]
    calc
      (∑ x : O, if c x.1.1 = c x.1.2 then (1 : ℝ) else 0)
        = ∑ x : O, monoIndicator c (qmap x) :=
            Finset.sum_congr rfl fun x _ => hval x
      _ = ∑ p : Pair n, ∑ x ∈ Finset.univ.filter (fun x : O => qmap x = p),
            monoIndicator c (qmap x) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := qmap) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ p : Pair n, 2 * monoIndicator c p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have hcongr : ∑ x ∈ Finset.univ.filter (fun x : O => qmap x = p),
                monoIndicator c (qmap x) =
              ∑ _x ∈ Finset.univ.filter (fun x : O => qmap x = p), monoIndicator c p := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [(Finset.mem_filter.mp hx).2]
            rw [hcongr, Finset.sum_const, hfib p]
            simp
      _ = 2 * ∑ p : Pair n, monoIndicator c p := by rw [← Finset.mul_sum]
  have hfull :
      (∑ u : Fin n, ∑ v : Fin n, if c u = c v then (1 : ℝ) else 0) =
        (∑ x : O, if c x.1.1 = c x.1.2 then (1 : ℝ) else 0) + (n : ℝ) := by
    have hsplit : ∀ u : Fin n,
        (∑ v : Fin n, if c u = c v then (1 : ℝ) else 0) =
          1 + ∑ v ∈ Finset.univ.filter (fun v : Fin n => u ≠ v),
            if c u = c v then (1 : ℝ) else 0 := by
      intro u
      have hu := Finset.add_sum_erase (s := Finset.univ)
        (f := fun v : Fin n => if c u = c v then (1 : ℝ) else 0) (a := u) (Finset.mem_univ u)
      rw [← hu]
      congr 1
      · simp
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp [ne_comm]
    calc
      (∑ u : Fin n, ∑ v : Fin n, if c u = c v then (1 : ℝ) else 0)
        = ∑ u : Fin n, (1 + ∑ v ∈ Finset.univ.filter (fun v : Fin n => u ≠ v),
            if c u = c v then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun u _ => hsplit u
      _ = (n : ℝ) + ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u ≠ v),
            if c u = c v then (1 : ℝ) else 0 := by
            rw [Finset.sum_add_distrib]
            simp
      _ = (∑ x : O, if c x.1.1 = c x.1.2 then (1 : ℝ) else 0) + (n : ℝ) := by
            rw [add_comm]
            congr 1
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun p hp =>
              ⟨(p.1, p.2), (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
              have h' : (u₁, v₁) = (u₂, v₂) := congrArg Subtype.val h
              cases h'
              rfl
            · intro x _
              exact ⟨⟨x.1.1, x.1.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, rfl⟩
            · intro _ _; rfl
  have hfib_sq :
      (∑ u : Fin n, ∑ v : Fin n, if c u = c v then (1 : ℝ) else 0) =
        ∑ i : Fin k, ((Finset.univ.filter (fun x : Fin n => c x = i)).card : ℝ) ^ 2 := by
    calc
      (∑ u : Fin n, ∑ v : Fin n, if c u = c v then (1 : ℝ) else 0)
        = ∑ u : Fin n, ∑ i : Fin k, if c u = i then
            ((Finset.univ.filter (fun v : Fin n => c v = i)).card : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have h1 : (∑ v : Fin n, if c u = c v then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun v : Fin n => c v = c u)).card : ℝ) := by
              rw [Finset.sum_boole]
              congr 2
              ext v
              simp [eq_comm]
            rw [h1]
            simp
      _ = ∑ i : Fin k, ∑ u : Fin n, if c u = i then
            ((Finset.univ.filter (fun v : Fin n => c v = i)).card : ℝ) else 0 := Finset.sum_comm
      _ = ∑ i : Fin k, ((Finset.univ.filter (fun x : Fin n => c x = i)).card : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
            simp [sq]
  linarith

lemma sum_sq_balanced_le {n k : ℕ} (hk : 0 < k) (c : Fin n → Fin k) :
    (∑ i : Fin k, ((Finset.univ.filter (fun x : Fin n => color hk x = i)).card : ℝ) ^ 2) ≤
      ∑ i : Fin k, ((Finset.univ.filter (fun x : Fin n => c x = i)).card : ℝ) ^ 2 := by
  let s : Fin k → ℝ := fun i => ((Finset.univ.filter (fun x : Fin n => c x = i)).card : ℝ)
  let b : Fin k → ℝ := fun i => ((Finset.univ.filter (fun x : Fin n => color hk x = i)).card : ℝ)
  let qn : ℕ := n / k
  let q : ℝ := (qn : ℝ)
  have hcard_eq : ∀ f : Fin n → Fin k,
      (∑ i : Fin k, ((Finset.univ.filter (fun x : Fin n => f x = i)).card : ℝ)) = (n : ℝ) := by
    intro f
    exact_mod_cast (by
      simpa [Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := f) (fun _ _ => Finset.mem_univ _)).symm :
      (∑ i : Fin k, (Finset.univ.filter (fun x : Fin n => f x = i)).card) = n)
  have hs_sum : ∑ i : Fin k, s i = (n : ℝ) := hcard_eq c
  have hb_sum : ∑ i : Fin k, b i = (n : ℝ) := hcard_eq (color hk)
  have hpoint : ∀ m : ℕ, q ^ 2 + (2 * q + 1) * ((m : ℝ) - q) ≤ (m : ℝ) ^ 2 := by
    intro m
    have hdiff : ((m : ℝ) - q) * ((m : ℝ) - (q + 1)) ≥ 0 := by
      rcases le_or_gt m qn with hle | hgt
      · have h1 : (m : ℝ) ≤ q := Nat.cast_le.mpr hle
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h1 : q + 1 ≤ (m : ℝ) := by
          have h2 : ((qn + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
          simpa [q] using h2
        exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hb_eq : ∀ i : Fin k,
      q ^ 2 + (2 * q + 1) * (b i - q) = b i ^ 2 := by
    intro i
    have hb_card : (Finset.univ.filter (fun x : Fin n => color hk x = i)).card =
        qn + if i.val < n % k then 1 else 0 := by
      rw [← Fintype.card_subtype]
      exact part1 n k hk i
    have hbi : b i = q + if i.val < n % k then 1 else 0 := by
      dsimp [b, q]
      rw [hb_card]
      split_ifs <;> push_cast <;> ring
    rw [hbi]
    split_ifs <;> ring
  have lhs_lin :
      ∑ i : Fin k, b i ^ 2 =
        ∑ i : Fin k, (q ^ 2 + (2 * q + 1) * (b i - q)) :=
    Finset.sum_congr rfl fun i _ => (hb_eq i).symm
  have rhs_ge :
      ∑ i : Fin k, (q ^ 2 + (2 * q + 1) * (s i - q)) ≤ ∑ i : Fin k, s i ^ 2 :=
    Finset.sum_le_sum fun i _ => hpoint _
  have hlin_eq :
      (∑ i : Fin k, (q ^ 2 + (2 * q + 1) * (b i - q))) =
        ∑ i : Fin k, (q ^ 2 + (2 * q + 1) * (s i - q)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hb_sum, hs_sum]
  linarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_314527.main := by
  intro n k m hk hkn hnm
  have hn2 : 2 ≤ n := by omega
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn2
  refine ⟨fun i => part1 n k hk i, ?_, ?_⟩
  · intro G hG
    rw [expectedRevenue_eq hn2, sum_edgeIndicator, hG, sum_edgeRevenue]
    unfold gameValue
    have hcr : (n.choose 2 : ℝ) ≠ 0 := hchoose_pos.ne'
    field_simp [hcr]
  · intro G hG c
    rw [expectedRevenue_eq hn2, sum_edgeRevenue, sum_edgeIndicator, hG]
    unfold gameValue
    have hmono_le :
        (∑ p : Pair n, monoIndicator (color hk) p) ≤ ∑ p : Pair n, monoIndicator c p := by
      have h1 := two_mul_sum_monoIndicator (n := n) (color hk)
      have h2 := two_mul_sum_monoIndicator (n := n) c
      have h3 := sum_sq_balanced_le (n := n) hk c
      linarith
    have hcr : (n.choose 2 : ℝ) ≠ 0 := hchoose_pos.ne'
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnum :
        (m : ℝ) * (2 * ∑ p : Pair n, monoIndicator (color hk) p - (n.choose 2 : ℝ)) ≤
          (2 * ∑ p : Pair n, monoIndicator c p - (n.choose 2 : ℝ)) * (m : ℝ) := by
      nlinarith
    calc
      (m : ℝ) * (2 * (∑ p : Pair n, monoIndicator (color hk) p) / (n.choose 2 : ℝ) - 1)
        = ((m : ℝ) * (2 * ∑ p : Pair n, monoIndicator (color hk) p - (n.choose 2 : ℝ))) /
            (n.choose 2 : ℝ) := by field_simp [hcr]
      _ ≤ ((2 * ∑ p : Pair n, monoIndicator c p - (n.choose 2 : ℝ)) * (m : ℝ)) /
            (n.choose 2 : ℝ) := div_le_div_of_nonneg_right hnum hchoose_pos.le
