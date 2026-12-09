import OMAStatements.S_mo_416567

/-!
# Proof for MathOverflow 416567

We prove that for every finite reduced crystallographic root system `P` with base `b` and every
non-root-of-unity `q ∈ kˣ`, the `k`-linear product `U^+_q(sl_2)_{i_1} ⋯ U^+_q(sl_2)_{i_r}` is
independent of the reduced expression `w = s_{i_1} ⋯ s_{i_r}` (under both the `{E_i, K_i}` and
`{E_i, K_i, K_i⁻¹}` conventions).

The proof proceeds in four parts:
1. **Generalized Vandermonde recurrence lemma**: Factoring the degree-`m` (`m ∈ {2, 3, 4}`)
   quantum Serre recurrence into commuting first-order shift operators over distinct roots
   `v^{m - 1 - 2s}` (`0 ≤ s < m`) and applying Lagrange interpolation shows that any `m` distinct
   indices span every term in the sequence.
2. **Rank-2 quantum Serre product identities (`A_1 × A_1, A_2, B_2, G_2`)**: Using Part 1, we show
   that for `m_x, m_y ∈ {1, 2, 3, 4}` matching every finite rank-2 Cartan pairing, the alternating
   submodule product `k[x] k[y] ⋯` of braid length `m ∈ {2, 3, 4, 6}` is left-closed under both
   `x` and `y` and therefore equals the full subalgebra `k⟨x, y⟩`. Applying `MulOpposite` gives the
   reversed alternating product identity.
3. **Cartan factorization**: Using `K_i E_j = q^{d_i A_{ij}} E_j K_i` and commutativity of the
   `K_i, K_i⁻¹`, we factor `U^+_q(sl_2)_i = k[E_i] · K_i`-part and pull all `K`-factors to the
   right across every rank-2 braid word, proving exact braid invariance of `wordSubmoduleProd`.
4. **Matsumoto's theorem for `RootPairing.weylGroup`**: Using inversion counts, the exchange
   condition via `RootPairing.Base.IsPos.reflectionPerm`, explicit rank-2 braid relations via
   `RootPairing.Equiv.weightHom_injective`, and explicit alternating-descent root formulas via
   `RootPairing.Base.height`, any two reduced words for the same Weyl group element are connected
   by rank-2 braid moves.
-/

namespace MO416567Proof

open OMA.S_mo_416567

/-! ### Part 1: Generalized Vandermonde recurrence lemma -/

section Recurrence

variable {k R : Type*} [Field k] [AddCommGroup R] [Module k R]

private def shiftOp (a : k) (u : ℕ → R) (j : ℕ) : R := u j - a • u (j + 1)

private def shiftOpList : List k → (ℕ → R) → (ℕ → R)
  | [], u => u
  | a :: rs, u => shiftOp a (shiftOpList rs u)

private lemma shiftOp_const_mul_pow (a b : k) (c : R) (j : ℕ) :
    shiftOp a (fun n => b ^ n • c) j = (1 - a * b) • (b ^ j • c) := by
  simp only [shiftOp, pow_succ', mul_smul, sub_smul, one_smul]

private lemma shiftOp_zero_eq (a : k) (ha : a ≠ 0) {N : ℕ} {u : ℕ → R}
    (hu : ∀ j, j < N → shiftOp a u j = 0) :
    ∀ j ≤ N, u j = (a⁻¹) ^ j • u 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hu j (by omega)
    simp only [shiftOp, sub_eq_zero] at h1
    have h2 : u (j + 1) = a⁻¹ • u j := by
      rw [h1, inv_smul_smul₀ ha]
    rw [h2, ih (by omega), pow_succ', mul_smul]

private lemma shiftOpList_eq_sum_exp :
    ∀ (rs : List k), rs.Nodup → (∀ a ∈ rs, a ≠ 0) →
      ∀ {N : ℕ} {u : ℕ → R},
        (∀ j, j + rs.length ≤ N → shiftOpList rs u j = 0) →
        ∃ c : Fin rs.length → R,
          ∀ j ≤ N, u j = ∑ s : Fin rs.length, ((rs.get s)⁻¹) ^ j • c s
  | [], _, _, N, u, hu => by
    refine ⟨Fin.elim0, fun j hj => ?_⟩
    dsimp only [List.length_nil]
    rw [Fin.sum_univ_zero]
    exact hu j (by simpa using hj)
  | a :: rs, hnd, hne, N, u, hu => by
    rw [List.nodup_cons] at hnd
    have ha : a ≠ 0 := hne a (List.mem_cons_self ..)
    have hrs_ne : ∀ b ∈ rs, b ≠ 0 := fun b hb => hne b (List.mem_cons_of_mem a hb)
    cases N with
    | zero =>
      refine ⟨fun s => if s.1 = 0 then u 0 else 0, fun j hj => ?_⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simp only [pow_zero, one_smul]
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp
    | succ N' =>
      have hw : ∀ j, j + rs.length ≤ N' → shiftOpList rs (shiftOp a u) j = 0 := by
        intro j hj
        have hcomm : ∀ (ls : List k) (f : ℕ → R) (n : ℕ),
            shiftOpList ls (shiftOp a f) n = shiftOp a (shiftOpList ls f) n := by
          intro ls
          induction ls with
          | nil => intro f n; rfl
          | cons b ls' ihls =>
            intro f n
            simp only [shiftOpList, shiftOp]
            rw [ihls f n, ihls f (n + 1)]
            simp only [shiftOp, smul_sub, sub_sub, smul_comm a b]
            abel
        rw [hcomm rs u j]
        exact hu j (by simp only [List.length_cons]; omega)
      obtain ⟨c, hc⟩ := shiftOpList_eq_sum_exp rs hnd.2 hrs_ne hw
      let d : Fin rs.length → R := fun s => (1 - a * (rs.get s)⁻¹)⁻¹ • c s
      let v : ℕ → R := fun j => u j - ∑ s : Fin rs.length, ((rs.get s)⁻¹) ^ j • d s
      have hv : ∀ j, j < N' + 1 → shiftOp a v j = 0 := by
        intro j hj
        have hlin : shiftOp a v j =
            shiftOp a u j - ∑ s : Fin rs.length,
              shiftOp a (fun n => ((rs.get s)⁻¹) ^ n • d s) j := by
          simp only [v, shiftOp, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
          abel
        rw [hlin, hc j (by omega)]
        have hterm : ∀ s : Fin rs.length,
            shiftOp a (fun n => ((rs.get s)⁻¹) ^ n • d s) j = ((rs.get s)⁻¹) ^ j • c s := by
          intro s
          rw [shiftOp_const_mul_pow]
          have hbne : rs.get s ≠ 0 := hrs_ne _ (List.get_mem _ _)
          have hab : a ≠ rs.get s := fun h => hnd.1 (h ▸ List.get_mem _ _)
          have h1 : 1 - a * (rs.get s)⁻¹ ≠ 0 := by
            intro h0
            have h0' : a * (rs.get s)⁻¹ = 1 := by
              have := sub_eq_zero.mp h0
              exact this.symm
            exact hab (by
              calc a = a * (rs.get s)⁻¹ * rs.get s := by field_simp [hbne]
                _ = 1 * rs.get s := by rw [h0']
                _ = rs.get s := one_mul _)
          simp only [d, smul_comm (1 - a * (rs.get s)⁻¹) (((rs.get s)⁻¹) ^ j),
            smul_inv_smul₀ h1]
        simp_rw [hterm, sub_self]
      have hv_eq := shiftOp_zero_eq a ha hv
      refine ⟨Fin.cons (v 0) d, fun j hj => ?_⟩
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, Fin.cons_zero, Fin.cons_succ]
      have hsub := hv_eq j hj
      simp only [v, sub_eq_iff_eq_add] at hsub
      dsimp only [v]
      rw [hsub]
      simp only [List.get_eq_getElem]

private lemma lagrange_basis_eval_pow {m : ℕ} (x : Fin m → k) (hinj : Function.Injective x)
    (x₀ : k) (s : Fin m) :
    ∑ a : Fin m, (∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) * (x a) ^ s.1 =
      x₀ ^ s.1 := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 s)
  let P : Polynomial k :=
    Polynomial.X ^ s.1 -
      ∑ a : Fin m, Polynomial.C ((x a) ^ s.1) *
        ∏ b ∈ Finset.univ.erase a,
          Polynomial.C (x a - x b)⁻¹ * (Polynomial.X - Polynomial.C (x b))
  have hdeg : P.natDegree < m ∨ P = 0 := by
    by_cases hP : P = 0
    · exact Or.inr hP
    · left
      have hd1 : (Polynomial.X ^ s.1 : Polynomial k).degree < (m : WithBot ℕ) := by
        rw [Polynomial.degree_X_pow]
        exact_mod_cast s.2
      have hd2 : (∑ a : Fin m, Polynomial.C ((x a) ^ s.1) *
          ∏ b ∈ Finset.univ.erase a,
            Polynomial.C (x a - x b)⁻¹ * (Polynomial.X - Polynomial.C (x b))).degree <
          (m : WithBot ℕ) := by
        have hterm_deg : ∀ a : Fin m, (Polynomial.C ((x a) ^ s.1) *
            ∏ b ∈ Finset.univ.erase a,
              Polynomial.C (x a - x b)⁻¹ * (Polynomial.X - Polynomial.C (x b))).degree <
            (m : WithBot ℕ) := by
          intro a
          refine (Polynomial.degree_mul_le _ _).trans_lt ?_
          have hC : (Polynomial.C ((x a) ^ s.1)).degree ≤ 0 := Polynomial.degree_C_le
          have hprod : (∏ b ∈ Finset.univ.erase a,
              Polynomial.C (x a - x b)⁻¹ * (Polynomial.X - Polynomial.C (x b))).degree ≤
              ((Finset.univ.erase a).card : WithBot ℕ) := by
            refine (Polynomial.degree_prod_le _ _).trans ?_
            calc ∑ b ∈ Finset.univ.erase a,
                  (Polynomial.C (x a - x b)⁻¹ * (Polynomial.X - Polynomial.C (x b))).degree
                ≤ ∑ _b ∈ Finset.univ.erase a, (1 : WithBot ℕ) := by
                  refine Finset.sum_le_sum fun b _ => ?_
                  refine (Polynomial.degree_mul_le _ _).trans ?_
                  have h1 : (Polynomial.C (x a - x b)⁻¹).degree ≤ 0 := Polynomial.degree_C_le
                  have h2 : (Polynomial.X - Polynomial.C (x b)).degree ≤ 1 := by
                    rw [Polynomial.degree_X_sub_C]
                  simpa using add_le_add h1 h2
              _ = ((Finset.univ.erase a).card : WithBot ℕ) := by simp
          have hcard : (Finset.univ.erase a).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
          rw [hcard] at hprod
          have hlt : (0 : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ) < (m : WithBot ℕ) := by
            rw [zero_add]
            exact_mod_cast Nat.sub_lt hm Nat.one_pos
          exact (add_le_add hC hprod).trans_lt hlt
        have hsum_deg : ∀ t : Finset (Fin m),
            (∑ a ∈ t, Polynomial.C ((x a) ^ s.1) *
              ∏ b ∈ Finset.univ.erase a,
                Polynomial.C (x a - x b)⁻¹ * (Polynomial.X - Polynomial.C (x b))).degree <
            (m : WithBot ℕ) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Polynomial.degree_zero]
            exact WithBot.bot_lt_coe m
          | insert a t' hat ih =>
            rw [Finset.sum_insert hat]
            exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hterm_deg a) ih)
        exact hsum_deg Finset.univ
      have hdegP : P.degree < (m : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans_lt (max_lt hd1 hd2)
      rw [Polynomial.degree_eq_natDegree hP] at hdegP
      exact_mod_cast hdegP
  have hroot : ∀ c : Fin m, P.eval (x c) = 0 := by
    intro c
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    rw [Finset.sum_eq_single c]
    · have hprod1 : ∏ b ∈ Finset.univ.erase c, (x c - x b)⁻¹ * (x c - x b) = 1 := by
        refine Finset.prod_eq_one fun b hb => ?_
        have hbc : x c - x b ≠ 0 := sub_ne_zero.mpr fun heq =>
          (Finset.mem_erase.mp hb).1 (hinj heq.symm)
        exact inv_mul_cancel₀ hbc
      rw [hprod1, mul_one, sub_self]
    · intro a _ hac
      have hmem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩
      rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  have hP0 : P = 0 := by
    rcases hdeg with hlt | h0
    · by_contra hne
      have hsub : Finset.univ.image x ⊆ P.roots.toFinset := by
        intro y hy
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hroot c
      have hc1 : (Finset.univ.image x).card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hc2 : P.roots.toFinset.card ≤ P.natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      have := (Finset.card_le_card hsub).trans hc2
      omega
    · exact h0
  have hev := congrArg (Polynomial.eval x₀) hP0
  simp only [P, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    sub_eq_zero] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [div_eq_inv_mul]

private lemma mem_submodule_of_exp_sum {m N : ℕ} {v : k} (hv0 : v ≠ 0)
    (hvn : ∀ n : ℕ, 0 < n → v ^ n ≠ 1) {u : ℕ → R}
    (hu : ∃ c : Fin m → R, ∀ j ≤ N,
      u j = ∑ s : Fin m, (v ^ ((m - 1 : ℤ) - 2 * (s.1 : ℤ))) ^ j • c s)
    {S : Submodule k R} (idx : Fin m → ℕ) (hidx_le : ∀ a, idx a ≤ N)
    (hidx_inj : Function.Injective idx) (hmem : ∀ a, u (idx a) ∈ S)
    {j₀ : ℕ} (hj₀ : j₀ ≤ N) : u j₀ ∈ S := by
  obtain ⟨c, hc⟩ := hu
  let x : Fin m → k := fun a => (v ^ (-2 : ℤ)) ^ idx a
  have hx_inj : Function.Injective x := by
    have haux : ∀ p q : ℕ, p < q → (v ^ (-2 : ℤ)) ^ p ≠ (v ^ (-2 : ℤ)) ^ q := by
      intro p q hlt hab
      have h1 : (v ^ (-2 : ℤ)) ^ p = v ^ (-2 * (p : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
      have h2 : (v ^ (-2 : ℤ)) ^ q = v ^ (-2 * (q : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
      rw [h1, h2] at hab
      have hpow : v ^ (2 * (q - p)) = 1 := by
        have h3 : v ^ (2 * (q - p) : ℕ) =
            v ^ (-2 * (p : ℤ)) * (v ^ (-2 * (q : ℤ)))⁻¹ := by
          rw [← zpow_neg, ← zpow_add₀ hv0, ← zpow_natCast]
          congr 1
          omega
        rw [h3, hab, mul_inv_cancel₀ (zpow_ne_zero _ hv0)]
      exact hvn (2 * (q - p)) (by omega) hpow
    intro a b hab
    by_contra hne
    have hidx_ne : idx a ≠ idx b := fun h => hne (hidx_inj h)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · exact haux _ _ hlt hab
    · exact haux _ _ hgt hab.symm
  let x₀ : k := (v ^ (-2 : ℤ)) ^ j₀
  have hcomb : u j₀ = ∑ a : Fin m,
      ((∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) *
        v ^ ((m - 1 : ℤ) * ((j₀ : ℤ) - (idx a : ℤ)))) • u (idx a) := by
    have hrewrite : ∀ j ≤ N, u j =
        ∑ s : Fin m, (v ^ ((m - 1 : ℤ) * (j : ℤ)) * ((v ^ (-2 : ℤ)) ^ j) ^ s.1) • c s := by
      intro j hj
      rw [hc j hj]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [← zpow_natCast (v ^ _), ← zpow_mul, ← zpow_natCast ((v ^ (-2 : ℤ)) ^ j),
        ← zpow_natCast (v ^ (-2 : ℤ)), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hv0]
      congr 1
      ring
    rw [hrewrite j₀ hj₀]
    conv_rhs =>
      arg 2
      ext a
      rw [hrewrite (idx a) (hidx_le a), Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [← mul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have hfactor : ∀ a : Fin m,
        ((∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) *
          v ^ ((m - 1 : ℤ) * ((j₀ : ℤ) - (idx a : ℤ)))) *
        (v ^ ((m - 1 : ℤ) * (idx a : ℤ)) * (x a) ^ s.1) =
        v ^ ((m - 1 : ℤ) * (j₀ : ℤ)) *
          ((∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) * (x a) ^ s.1) := by
      intro a
      have hexp : v ^ ((m - 1 : ℤ) * ((j₀ : ℤ) - (idx a : ℤ))) *
          v ^ ((m - 1 : ℤ) * (idx a : ℤ)) = v ^ ((m - 1 : ℤ) * (j₀ : ℤ)) := by
        rw [← zpow_add₀ hv0]
        congr 1
        ring
      calc ((∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) *
              v ^ ((m - 1 : ℤ) * ((j₀ : ℤ) - (idx a : ℤ)))) *
            (v ^ ((m - 1 : ℤ) * (idx a : ℤ)) * (x a) ^ s.1)
          = (∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) *
              (v ^ ((m - 1 : ℤ) * ((j₀ : ℤ) - (idx a : ℤ))) *
                v ^ ((m - 1 : ℤ) * (idx a : ℤ))) * (x a) ^ s.1 := by ring
        _ = (∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) *
              v ^ ((m - 1 : ℤ) * (j₀ : ℤ)) * (x a) ^ s.1 := by rw [hexp]
        _ = v ^ ((m - 1 : ℤ) * (j₀ : ℤ)) *
              ((∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) * (x a) ^ s.1) := by ring
    change v ^ ((m - 1 : ℤ) * (j₀ : ℤ)) * x₀ ^ s.1 =
      ∑ a : Fin m,
        ((∏ b ∈ Finset.univ.erase a, (x₀ - x b) / (x a - x b)) *
          v ^ ((m - 1 : ℤ) * ((j₀ : ℤ) - (idx a : ℤ)))) *
        (v ^ ((m - 1 : ℤ) * (idx a : ℤ)) * (x a) ^ s.1)
    simp_rw [hfactor, ← Finset.mul_sum, lagrange_basis_eval_pow x hx_inj x₀ s]
  rw [hcomb]
  exact Submodule.sum_mem S fun a _ => Submodule.smul_mem S _ (hmem a)

private lemma qBinom_2_0 (v : k) : qBinom v 2 0 = 1 := rfl
private lemma qBinom_2_1 (v : k) : qBinom v 2 1 = v + v⁻¹ := by simp [qBinom]
private lemma qBinom_2_2 (v : k) : qBinom v 2 2 = 1 := by simp [qBinom]

private lemma qBinom_3_0 (v : k) : qBinom v 3 0 = 1 := rfl
private lemma qBinom_3_1 {v : k} (hv : v ≠ 0) : qBinom v 3 1 = v ^ 2 + 1 + v⁻¹ ^ 2 := by
  simp [qBinom]; field_simp [hv]
private lemma qBinom_3_2 {v : k} (hv : v ≠ 0) : qBinom v 3 2 = v ^ 2 + 1 + v⁻¹ ^ 2 := by
  simp [qBinom]; field_simp [hv]; ring
private lemma qBinom_3_3 (v : k) : qBinom v 3 3 = 1 := by simp [qBinom]

private lemma qBinom_4_0 (v : k) : qBinom v 4 0 = 1 := rfl
private lemma qBinom_4_1 {v : k} (hv : v ≠ 0) :
    qBinom v 4 1 = v ^ 3 + v + v⁻¹ + v⁻¹ ^ 3 := by
  simp [qBinom]; field_simp [hv]
private lemma qBinom_4_2 {v : k} (hv : v ≠ 0) :
    qBinom v 4 2 = v ^ 4 + v ^ 2 + 2 + v⁻¹ ^ 2 + v⁻¹ ^ 4 := by
  simp [qBinom]; field_simp [hv]; ring
private lemma qBinom_4_3 {v : k} (hv : v ≠ 0) :
    qBinom v 4 3 = v ^ 3 + v + v⁻¹ + v⁻¹ ^ 3 := by
  simp [qBinom]; field_simp [hv]; ring
private lemma qBinom_4_4 (v : k) : qBinom v 4 4 = 1 := by simp [qBinom]

private lemma serre_shiftOp_2 {v : k} (hv : v ≠ 0) {u : ℕ → R} (j : ℕ)
    (h : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom v 2 r) • u (j + r) = 0) :
    shiftOpList [v⁻¹, v] u j = 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    qBinom_2_0, qBinom_2_1, qBinom_2_2] at h
  simp only [shiftOpList, shiftOp, add_assoc]
  have h1 : (1 : ℕ) + 1 = 2 := rfl
  simp only [h1]
  have heq : u j - v • u (j + 1) - v⁻¹ • (u (j + 1) - v • u (j + 2)) =
      ((-1 : k) ^ 0 * 1) • u (j + 0) + ((-1 : k) ^ 1 * (v + v⁻¹)) • u (j + 1) +
        ((-1 : k) ^ 2 * 1) • u (j + 2) := by
    simp only [smul_sub, ← mul_smul, inv_mul_cancel₀ hv, pow_zero, pow_one, mul_one,
      neg_one_sq, add_zero]
    module
  rw [heq, h]

private lemma serre_shiftOp_3 {v : k} (hv : v ≠ 0) {u : ℕ → R} (j : ℕ)
    (h : ∑ r ∈ Finset.range 4, ((-1 : k) ^ r * qBinom v 3 r) • u (j + r) = 0) :
    shiftOpList [v⁻¹ ^ 2, 1, v ^ 2] u j = 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    qBinom_3_0, qBinom_3_1 hv, qBinom_3_2 hv, qBinom_3_3] at h
  simp only [shiftOpList, shiftOp, add_assoc]
  have hn : (1 : ℕ) + 1 = 2 ∧ (1 : ℕ) + 2 = 3 := ⟨rfl, rfl⟩
  simp only [hn.1, hn.2]
  have h1 : v⁻¹ ^ 2 * v ^ 2 = 1 := by field_simp [hv]
  have heq : u j - v ^ 2 • u (j + 1) - (1 : k) • (u (j + 1) - v ^ 2 • u (j + 2)) -
        v⁻¹ ^ 2 • (u (j + 1) - v ^ 2 • u (j + 2) -
          (1 : k) • (u (j + 2) - v ^ 2 • u (j + 3))) =
      ((-1 : k) ^ 0 * 1) • u (j + 0) +
        ((-1 : k) ^ 1 * (v ^ 2 + 1 + v⁻¹ ^ 2)) • u (j + 1) +
        ((-1 : k) ^ 2 * (v ^ 2 + 1 + v⁻¹ ^ 2)) • u (j + 2) +
        ((-1 : k) ^ 3 * 1) • u (j + 3) := by
    have hc3 : (-1 : k) ^ 3 = -1 := by ring
    simp only [one_smul, smul_sub, pow_zero, pow_one, neg_one_sq, hc3, mul_one, add_zero]
    simp only [← mul_smul, h1]
    module
  exact heq.trans h

private lemma serre_shiftOp_4 {v : k} (hv : v ≠ 0) {u : ℕ → R} (j : ℕ)
    (h : ∑ r ∈ Finset.range 5, ((-1 : k) ^ r * qBinom v 4 r) • u (j + r) = 0) :
    shiftOpList [v⁻¹ ^ 3, v⁻¹, v, v ^ 3] u j = 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    qBinom_4_0, qBinom_4_1 hv, qBinom_4_2 hv, qBinom_4_3 hv, qBinom_4_4] at h
  simp only [shiftOpList, shiftOp, add_assoc]
  have hn : (1 : ℕ) + 1 = 2 ∧ (1 : ℕ) + 2 = 3 ∧ (1 : ℕ) + 3 = 4 := ⟨rfl, rfl, rfl⟩
  simp only [hn.1, hn.2.1, hn.2.2]
  have heq :
      u j - v ^ 3 • u (j + 1) - v • (u (j + 1) - v ^ 3 • u (j + 2)) -
        v⁻¹ • (u (j + 1) - v ^ 3 • u (j + 2) - v • (u (j + 2) - v ^ 3 • u (j + 3))) -
        v⁻¹ ^ 3 • (u (j + 1) - v ^ 3 • u (j + 2) - v • (u (j + 2) - v ^ 3 • u (j + 3)) -
          v⁻¹ • (u (j + 2) - v ^ 3 • u (j + 3) - v • (u (j + 3) - v ^ 3 • u (j + 4)))) =
      ((-1 : k) ^ 0 * 1) • u (j + 0) +
        ((-1 : k) ^ 1 * (v ^ 3 + v + v⁻¹ + v⁻¹ ^ 3)) • u (j + 1) +
        ((-1 : k) ^ 2 * (v ^ 4 + v ^ 2 + 2 + v⁻¹ ^ 2 + v⁻¹ ^ 4)) • u (j + 2) +
        ((-1 : k) ^ 3 * (v ^ 3 + v + v⁻¹ + v⁻¹ ^ 3)) • u (j + 3) +
        ((-1 : k) ^ 4 * 1) • u (j + 4) := by
    have ha2 : v ^ 4 + v ^ 2 + 2 + v⁻¹ ^ 2 + v⁻¹ ^ 4 =
        v * v ^ 3 + v⁻¹ * v ^ 3 + v⁻¹ * v + v⁻¹ ^ 3 * v ^ 3 +
          v⁻¹ ^ 3 * v + v⁻¹ ^ 3 * v⁻¹ := by field_simp [hv]; ring
    have ha3 : v ^ 3 + v + v⁻¹ + v⁻¹ ^ 3 =
        v⁻¹ * (v * v ^ 3) + v⁻¹ ^ 3 * (v * v ^ 3) +
          v⁻¹ ^ 3 * (v⁻¹ * v ^ 3) + v⁻¹ ^ 3 * (v⁻¹ * v) := by field_simp [hv]
    have ha4 : (1 : k) = v⁻¹ ^ 3 * (v⁻¹ * (v * v ^ 3)) := by field_simp [hv]
    have hc3 : (-1 : k) ^ 3 = -1 := by ring
    have hc4 : (-1 : k) ^ 4 = 1 := by ring
    simp only [smul_sub, ← mul_smul, pow_zero, pow_one, neg_one_sq, hc3, hc4,
      mul_one, add_zero]
    rw [ha2]
    nth_rw 2 [ha3]
    rw [← ha4]
    module
  exact heq.trans h

private lemma serre_span_2 {v : k} (hv0 : v ≠ 0) (hvn : ∀ n : ℕ, 0 < n → v ^ n ≠ 1)
    {N : ℕ} {u : ℕ → R}
    (hu : ∀ j, j + 2 ≤ N →
      ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom v 2 r) • u (j + r) = 0)
    {S : Submodule k R} {a b j₀ : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hab : a ≠ b) (hj₀ : j₀ ≤ N)
    (hma : u a ∈ S) (hmb : u b ∈ S) : u j₀ ∈ S := by
  have hnd : ([v⁻¹, v] : List k).Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true, List.not_mem_nil,
      not_false_eq_true]
    intro heq
    exact hvn 2 (by omega) (by rw [sq]; nth_rw 1 [← heq]; exact inv_mul_cancel₀ hv0)
  have hne : ∀ x ∈ ([v⁻¹, v] : List k), x ≠ 0 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact inv_ne_zero hv0
    · exact hv0
  obtain ⟨c, hc⟩ := shiftOpList_eq_sum_exp [v⁻¹, v] hnd hne
    (fun j hj => serre_shiftOp_2 hv0 j (hu j hj))
  refine mem_submodule_of_exp_sum (m := 2) hv0 hvn ⟨c, fun j hj => ?_⟩ ![a, b]
    (by intro i; fin_cases i <;> assumption)
    (by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [hab.symm])
    (by intro i; fin_cases i <;> assumption) hj₀
  rw [hc j hj]
  dsimp only [List.length_cons, List.length_nil]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [List.get_eq_getElem]

private lemma serre_span_3 {v : k} (hv0 : v ≠ 0) (hvn : ∀ n : ℕ, 0 < n → v ^ n ≠ 1)
    {N : ℕ} {u : ℕ → R}
    (hu : ∀ j, j + 3 ≤ N →
      ∑ r ∈ Finset.range 4, ((-1 : k) ^ r * qBinom v 3 r) • u (j + r) = 0)
    {S : Submodule k R} (idx : Fin 3 → ℕ) (hle : ∀ i, idx i ≤ N)
    (hinj : Function.Injective idx) (hmem : ∀ i, u (idx i) ∈ S)
    {j₀ : ℕ} (hj₀ : j₀ ≤ N) : u j₀ ∈ S := by
  have hnd : ([v⁻¹ ^ 2, 1, v ^ 2] : List k).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · exact hvn 2 (by omega) (by rw [← inv_eq_one, ← inv_pow, h])
      · have h4 : v ^ 4 = 1 := by
          have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
          rw [this]; nth_rw 1 [← h]; field_simp [hv0]
        exact hvn 4 (by omega) h4
    · intro h; exact hvn 2 (by omega) h.symm
  have hne : ∀ x ∈ ([v⁻¹ ^ 2, 1, v ^ 2] : List k), x ≠ 0 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact pow_ne_zero 2 (inv_ne_zero hv0)
    · exact one_ne_zero
    · exact pow_ne_zero 2 hv0
  obtain ⟨c, hc⟩ := shiftOpList_eq_sum_exp [v⁻¹ ^ 2, 1, v ^ 2] hnd hne
    (fun j hj => serre_shiftOp_3 hv0 j (hu j hj))
  refine mem_submodule_of_exp_sum (m := 3) hv0 hvn ⟨c, fun j hj => ?_⟩ idx hle hinj hmem hj₀
  rw [hc j hj]
  dsimp only [List.length_cons, List.length_nil]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [List.get_eq_getElem, zpow_neg]

private lemma serre_span_4 {v : k} (hv0 : v ≠ 0) (hvn : ∀ n : ℕ, 0 < n → v ^ n ≠ 1)
    {N : ℕ} {u : ℕ → R}
    (hu : ∀ j, j + 4 ≤ N →
      ∑ r ∈ Finset.range 5, ((-1 : k) ^ r * qBinom v 4 r) • u (j + r) = 0)
    {S : Submodule k R} (idx : Fin 4 → ℕ) (hle : ∀ i, idx i ≤ N)
    (hinj : Function.Injective idx) (hmem : ∀ i, u (idx i) ∈ S)
    {j₀ : ℕ} (hj₀ : j₀ ≤ N) : u j₀ ∈ S := by
  have hnd : ([v⁻¹ ^ 3, v⁻¹, v, v ^ 3] : List k).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | h | h)
      · exact hvn 2 (by omega) (by
          have : v ^ 2 = v ^ 3 * v⁻¹ := by field_simp [hv0]
          rw [this, ← h]; field_simp [hv0])
      · exact hvn 4 (by omega) (by
          have : v ^ 4 = v * v ^ 3 := by ring
          rw [this]; nth_rw 1 [← h]; field_simp [hv0])
      · exact hvn 6 (by omega) (by
          have : v ^ 6 = v ^ 3 * v ^ 3 := by ring
          rw [this]; nth_rw 1 [← h]; field_simp [hv0])
    · rintro (h | h)
      · exact hvn 2 (by omega) (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel₀ hv0)
      · exact hvn 4 (by omega) (by
          have : v ^ 4 = v * v ^ 3 := by ring
          rw [this, ← h, mul_inv_cancel₀ hv0])
    · intro h
      exact hvn 2 (by omega) (by
        have : v ^ 2 = v ^ 3 * v⁻¹ := by field_simp [hv0]
        rw [this, ← h, mul_inv_cancel₀ hv0])
  have hne : ∀ x ∈ ([v⁻¹ ^ 3, v⁻¹, v, v ^ 3] : List k), x ≠ 0 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact pow_ne_zero 3 (inv_ne_zero hv0)
    · exact inv_ne_zero hv0
    · exact hv0
    · exact pow_ne_zero 3 hv0
  obtain ⟨c, hc⟩ := shiftOpList_eq_sum_exp [v⁻¹ ^ 3, v⁻¹, v, v ^ 3] hnd hne
    (fun j hj => serre_shiftOp_4 hv0 j (hu j hj))
  refine mem_submodule_of_exp_sum (m := 4) hv0 hvn ⟨c, fun j hj => ?_⟩ idx hle hinj hmem hj₀
  rw [hc j hj]
  dsimp only [List.length_cons, List.length_nil]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [List.get_eq_getElem, zpow_neg]

end Recurrence

/-! ### Part 2: Rank-2 quantum Serre product identities (`A_2`, `B_2`, `G_2`) -/

section Rank2

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

private def subAlg (x : R) : Submodule k R := (Algebra.adjoin k ({x} : Set R)).toSubmodule

private lemma pow_mem_subAlg (x : R) (n : ℕ) : x ^ n ∈ subAlg (k := k) x :=
  Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) n

private lemma one_mem_subAlg (x : R) : (1 : R) ∈ subAlg (k := k) x :=
  Subalgebra.one_mem _

private lemma mul_mem_subAlg_left (x : R) {a : R} (ha : a ∈ subAlg (k := k) x) :
    x * a ∈ subAlg (k := k) x :=
  Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) ha

private lemma mul_mem_subAlg_right (x : R) {a : R} (ha : a ∈ subAlg (k := k) x) :
    a * x ∈ subAlg (k := k) x :=
  Subalgebra.mul_mem _ ha (Algebra.subset_adjoin (Set.mem_singleton x))

private lemma subAlg_eq_span_pow (x : R) :
    subAlg (k := k) x = Submodule.span k (Set.range (fun n : ℕ => x ^ n)) := by
  apply le_antisymm
  · let S : Subalgebra k R :=
      { Submodule.span k (Set.range (fun n : ℕ => x ^ n)) with
        one_mem' := Submodule.subset_span ⟨0, pow_zero x⟩
        mul_mem' := by
          intro a b ha hb
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨m, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
            · rintro _ ⟨n, rfl⟩
              exact Submodule.subset_span ⟨m + n, pow_add x m n⟩
            · simp
            · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
            · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
          · simp
          · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
          · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, pow_zero x⟩) }
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨1, pow_one x⟩) : ({x} : Set R) ⊆ S)
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact pow_mem_subAlg x n

private lemma mul_le_adjoin_pair {x y : R} {M₁ M₂ : Submodule k R}
    (h1 : M₁ ≤ (Algebra.adjoin k ({x, y} : Set R)).toSubmodule)
    (h2 : M₂ ≤ (Algebra.adjoin k ({x, y} : Set R)).toSubmodule) :
    M₁ * M₂ ≤ (Algebra.adjoin k ({x, y} : Set R)).toSubmodule :=
  Submodule.mul_le.mpr fun _ ha _ hb => Subalgebra.mul_mem _ (h1 ha) (h2 hb)

private lemma subAlg_le_adjoin_left (x y : R) :
    subAlg (k := k) x ≤ (Algebra.adjoin k ({x, y} : Set R)).toSubmodule :=
  Algebra.adjoin_mono (by simp)

private lemma subAlg_le_adjoin_right (x y : R) :
    subAlg (k := k) y ≤ (Algebra.adjoin k ({x, y} : Set R)).toSubmodule :=
  Algebra.adjoin_mono (by simp)

private lemma adjoin_pair_le_of_left_closed {x y : R} {W : Submodule k R}
    (h1 : (1 : R) ∈ W) (hx : ∀ w ∈ W, x * w ∈ W) (hy : ∀ w ∈ W, y * w ∈ W) :
    (Algebra.adjoin k ({x, y} : Set R)).toSubmodule ≤ W := by
  let L : Subalgebra k R :=
    { carrier := {a : R | ∀ w ∈ W, a * w ∈ W}
      mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
      one_mem' := fun w hw => by rwa [one_mul]
      add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact W.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ => by rw [zero_mul]; exact W.zero_mem
      algebraMap_mem' := fun c w hw => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact W.smul_mem c hw }
  have hsub : Algebra.adjoin k ({x, y} : Set R) ≤ L := by
    refine Algebra.adjoin_le ?_
    rintro z (rfl | rfl)
    · exact hx
    · exact hy
  intro a ha
  simpa using hsub ha 1 h1

private lemma word_serre_shift {v : k} {m : ℕ} {x y : R}
    (hserre : ∑ r ∈ Finset.range (m + 1),
      ((-1 : k) ^ r * qBinom v m r) • (x ^ (m - r) * y * x ^ r) = 0)
    (N : ℕ) (j : ℕ) (hj : j + m ≤ N) :
    ∑ r ∈ Finset.range (m + 1),
      ((-1 : k) ^ r * qBinom v m r) • (x ^ (N - (j + r)) * y * x ^ (j + r)) = 0 := by
  have hmul : x ^ (N - (j + m)) *
      (∑ r ∈ Finset.range (m + 1),
        ((-1 : k) ^ r * qBinom v m r) • (x ^ (m - r) * y * x ^ r)) * x ^ j = 0 := by
    rw [hserre, mul_zero, zero_mul]
  rw [Finset.mul_sum, Finset.sum_mul] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  have hexp : N - (j + m) + (m - r) = N - (j + r) := by omega
  calc x ^ (N - (j + r)) * y * x ^ (j + r)
      = x ^ (N - (j + m) + (m - r)) * y * x ^ (r + j) := by rw [hexp, add_comm j r]
    _ = (x ^ (N - (j + m)) * x ^ (m - r)) * y * (x ^ r * x ^ j) := by rw [pow_add, pow_add]
    _ = x ^ (N - (j + m)) * (x ^ (m - r) * y * x ^ r) * x ^ j := by simp only [mul_assoc]

private lemma word_mem_mul_left_subAlg (x : R) {M : Submodule k R} {w : R}
    (hw : w ∈ subAlg (k := k) x * M) : x * w ∈ subAlg (k := k) x * M := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro a ha b hb
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul (mul_mem_subAlg_left x ha) hb
  · intro a b ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb

private lemma word_mem_mul_right_subAlg (x : R) {M : Submodule k R} {w : R}
    (hw : w ∈ M * subAlg (k := k) x) : w * x ∈ M * subAlg (k := k) x := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro a ha b hb
    rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mul_mem_subAlg_right x hb)
  · intro a b ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb

/-! #### Rank-2 case `m = 2`: commuting generators -/

private lemma rank2_comm {x y : R} (hxy : x * y = y * x) :
    subAlg (k := k) x * subAlg (k := k) y = (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
  apply le_antisymm
  · exact mul_le_adjoin_pair (subAlg_le_adjoin_left x y) (subAlg_le_adjoin_right x y)
  · refine adjoin_pair_le_of_left_closed
      (by simpa using Submodule.mul_mem_mul (one_mem_subAlg (k := k) x) (one_mem_subAlg (k := k) y))
      (fun w hw => word_mem_mul_left_subAlg x hw) ?_
    intro w hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro a ha b hb
      rw [subAlg_eq_span_pow] at ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨n, rfl⟩
        have hcomm : y * x ^ n = x ^ n * y := (Commute.pow_right hxy.symm n)
        rw [← mul_assoc, hcomm, mul_assoc]
        exact Submodule.mul_mem_mul (pow_mem_subAlg x n) (mul_mem_subAlg_left y hb)
      · simp
      · intro u v _ _ hu hv; rw [add_mul, mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [smul_mul_assoc, Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hu
    · intro a b ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb

/-! #### Helper: `y * x^a ∈ W` reduction when `m_x = 2` -/

private lemma serre2_push_left {v : k} (hv0 : v ≠ 0) (hvn : ∀ n : ℕ, 0 < n → v ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom v 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    {W : Submodule k R} {a : ℕ} (ha : 2 ≤ a) (r : R)
    (h0 : x ^ a * y * r ∈ W) (h1 : x * y * x ^ (a - 1) * r ∈ W) :
    y * x ^ a * r ∈ W := by
  have hu : ∀ j, j + 2 ≤ a →
      ∑ t ∈ Finset.range 3,
        ((-1 : k) ^ t * qBinom v 2 t) • (x ^ (a - (j + t)) * y * x ^ (j + t) * r) = 0 := by
    intro j hj
    have h0' := congrArg (· * r) (word_serre_shift hsx a j hj)
    rw [zero_mul, Finset.sum_mul] at h0'
    simpa only [Algebra.smul_mul_assoc] using h0'
  have hres := serre_span_2 (u := fun t => x ^ (a - t) * y * x ^ t * r) hv0 hvn hu (S := W)
    (a := 0) (b := a - 1) (j₀ := a) (by omega) (by omega) (by omega) (le_refl a)
    (by simpa using h0)
    (by rw [show a - (a - 1) = 1 by omega, pow_one]; exact h1)
  simpa using hres

private lemma serre2_collapse_mid {v : k} (hv0 : v ≠ 0) (hvn : ∀ n : ℕ, 0 < n → v ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom v 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    {W : Submodule k R} {l r : R} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h0 : l * (x ^ (p + q) * y) * r ∈ W) (hN : l * (y * x ^ (p + q)) * r ∈ W) :
    l * (x ^ p * y * x ^ q) * r ∈ W := by
  have hu : ∀ j, j + 2 ≤ p + q →
      ∑ t ∈ Finset.range 3,
        ((-1 : k) ^ t * qBinom v 2 t) •
          (l * (x ^ (p + q - (j + t)) * y * x ^ (j + t)) * r) = 0 := by
    intro j hj
    have h0' := congrArg (fun z => l * z * r) (word_serre_shift hsx (p + q) j hj)
    rw [mul_zero, zero_mul, Finset.mul_sum, Finset.sum_mul] at h0'
    simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using h0'
  have hres := serre_span_2
    (u := fun t => l * (x ^ (p + q - t) * y * x ^ t) * r) hv0 hvn hu (S := W)
    (a := 0) (b := p + q) (j₀ := q) (by omega) (le_refl _) (by omega) (by omega)
    (by simpa using h0) (by simpa using hN)
  have hsub : p + q - q = p := by omega
  simpa [hsub] using hres

/-! #### Rank-2 case `A_2` (`m_x = 2, m_y = 2`) -/

private lemma rank2_A2 {vx vy : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    (hvy0 : vy ≠ 0) (hvyn : ∀ n : ℕ, 0 < n → vy ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (hsy : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vy 2 r) • (y ^ (2 - r) * x * y ^ r) = 0) :
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x =
      (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
  set W : Submodule k R := subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x
  have hmem3 : ∀ a b c : ℕ, x ^ a * y ^ b * x ^ c ∈ W := fun a b c =>
    Submodule.mul_mem_mul (Submodule.mul_mem_mul (pow_mem_subAlg x a) (pow_mem_subAlg y b))
      (pow_mem_subAlg x c)
  have hleftX : ∀ w ∈ W, x * w ∈ W := by
    intro w hw
    have : W = subAlg (k := k) x * (subAlg (k := k) y * subAlg (k := k) x) := mul_assoc _ _ _
    rw [this] at hw ⊢
    exact word_mem_mul_left_subAlg x hw
  have hrightX : ∀ w ∈ W, w * x ∈ W := fun w hw => word_mem_mul_right_subAlg x hw
  have hkey : ∀ a b : ℕ, y * x ^ a * y ^ b ∈ W := by
    intro a
    induction a with
    | zero =>
      intro b
      have : y * x ^ 0 * y ^ b = x ^ 0 * y ^ (1 + b) * x ^ 0 := by
        simp [pow_add, pow_one]
      rw [this]; exact hmem3 0 (1 + b) 0
    | succ a ih =>
      intro b
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb
          have : y * x ^ 1 * y ^ 0 = x ^ 0 * y ^ 1 * x ^ 1 := by simp
          rw [this]; exact hmem3 0 1 1
        · have := serre2_collapse_mid (v := vy) hvy0 hvyn hsy (W := W) (l := 1) (r := 1)
            (p := 1) (q := b) (by omega) (by omega)
            (by simpa [pow_add, mul_assoc] using hmem3 0 (1 + b) 1)
            (by simpa [pow_add, mul_assoc] using hmem3 1 (1 + b) 0)
          simpa using this
      · refine serre2_push_left hvx0 hvxn hsx (a := a + 1) (by omega) (y ^ b) ?_ ?_
        · have : x ^ (a + 1) * y * y ^ b = x ^ (a + 1) * y ^ (1 + b) * x ^ 0 := by
            simp [pow_add, mul_assoc]
          rw [this]; exact hmem3 (a + 1) (1 + b) 0
        · have hstep : x * y * x ^ a * y ^ b = x * (y * x ^ a * y ^ b) := by
            simp only [mul_assoc]
          rw [show a + 1 - 1 = a by omega, hstep]
          exact hleftX _ (ih b)
  apply le_antisymm
  · exact mul_le_adjoin_pair
      (mul_le_adjoin_pair (subAlg_le_adjoin_left x y) (subAlg_le_adjoin_right x y))
      (subAlg_le_adjoin_left x y)
  · refine adjoin_pair_le_of_left_closed (by simpa using hmem3 0 0 0) hleftX ?_
    intro w hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro u hu z hz
      refine Submodule.mul_induction_on hu ?_ ?_
      · intro p hp q hq
        rw [subAlg_eq_span_pow] at hp hq
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · rintro _ ⟨a, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
          · rintro _ ⟨b, rfl⟩
            rw [subAlg_eq_span_pow] at hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · rintro _ ⟨c, rfl⟩
              have hprod : y * (x ^ a * y ^ b * x ^ c) = (y * x ^ a * y ^ b) * x ^ c := by
                simp only [mul_assoc]
              rw [hprod]
              have hrpow : ∀ n (t : R), t ∈ W → t * x ^ n ∈ W := by
                intro n
                induction n with
                | zero => intro t ht; simpa using ht
                | succ n ihn =>
                  intro t ht
                  rw [pow_succ, ← mul_assoc]
                  exact hrightX _ (ihn t ht)
              exact hrpow c _ (hkey a b)
            · simp
            · intro s t _ _ hs ht; rw [mul_add, mul_add]; exact W.add_mem hs ht
            · intro c s _ hs
              rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm]; exact W.smul_mem c hs
          · simp
          · intro s t _ _ hs ht; rw [mul_add, add_mul, mul_add]; exact W.add_mem hs ht
          · intro c s _ hs
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
            exact W.smul_mem c hs
        · simp
        · intro s t _ _ hs ht; rw [add_mul, add_mul, mul_add]; exact W.add_mem hs ht
        · intro c s _ hs
          rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          exact W.smul_mem c hs
      · intro s t hs ht; rw [add_mul, mul_add]; exact W.add_mem hs ht
    · intro s t hs ht; rw [mul_add]; exact W.add_mem hs ht

/-! #### Rank-2 case `B_2` (`m_x = 2, m_y = 3`) -/

private lemma rank2_B2 {vx vy : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    (hvy0 : vy ≠ 0) (hvyn : ∀ n : ℕ, 0 < n → vy ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (hsy : ∑ r ∈ Finset.range 4, ((-1 : k) ^ r * qBinom vy 3 r) • (y ^ (3 - r) * x * y ^ r) = 0) :
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y =
      (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
  set W : Submodule k R :=
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y
  have hmem4 : ∀ a b c d : ℕ, x ^ a * y ^ b * x ^ c * y ^ d ∈ W := fun a b c d =>
    Submodule.mul_mem_mul
      (Submodule.mul_mem_mul
        (Submodule.mul_mem_mul (pow_mem_subAlg x a) (pow_mem_subAlg y b))
        (pow_mem_subAlg x c))
      (pow_mem_subAlg y d)
  have hmem3_212 : ∀ b c d : ℕ, y ^ b * x ^ c * y ^ d ∈ W := fun b c d => by
    have := hmem4 0 b c d; simpa using this
  have hmem3_121 : ∀ a b c : ℕ, x ^ a * y ^ b * x ^ c ∈ W := fun a b c => by
    have := hmem4 a b c 0; simpa using this
  have hmem2_21 : ∀ b c : ℕ, y ^ b * x ^ c ∈ W := fun b c => by
    have := hmem4 0 b c 0; simpa using this
  have hleftX : ∀ w ∈ W, x * w ∈ W := by
    intro w hw
    have : W = subAlg (k := k) x * (subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y) := by
      simp only [W, mul_assoc]
    rw [this] at hw ⊢
    exact word_mem_mul_left_subAlg x hw
  have hrightY : ∀ w ∈ W, w * y ∈ W := fun w hw => word_mem_mul_right_subAlg y hw
  have hlemmaA : ∀ p c : ℕ, y ^ p * x * y * x ^ c ∈ W := by
    intro p c
    by_cases hc : c = 0
    · subst hc; simpa [mul_assoc] using hmem3_212 p 1 1
    · have := serre2_collapse_mid (v := vx) hvx0 hvxn hsx (W := W) (l := y ^ p) (r := 1)
        (p := 1) (q := c) (by omega) (by omega)
        (by simpa [mul_assoc] using hmem3_212 p (1 + c) 1)
        (by
          have h1 : y ^ p * (y * x ^ (1 + c)) * 1 = y ^ (p + 1) * x ^ (1 + c) := by
            rw [pow_succ]; simp only [mul_assoc, mul_one]
          rw [h1]; exact hmem2_21 (p + 1) (1 + c))
      simpa [mul_assoc] using this
  have hkey : ∀ a b c : ℕ, y * x ^ a * y ^ b * x ^ c ∈ W := by
    intro a
    induction a with
    | zero =>
      intro b c
      have : y * x ^ 0 * y ^ b * x ^ c = y ^ (1 + b) * x ^ c := by
        simp [pow_add, mul_assoc]
      rw [this]; exact hmem2_21 (1 + b) c
    | succ a ih =>
      intro b c
      by_cases ha : a = 0
      · subst ha
        by_cases hb0 : b = 0
        · subst hb0
          have : y * x ^ 1 * y ^ 0 * x ^ c = y ^ 1 * x ^ (1 + c) := by
            simp [pow_add, mul_assoc]
          rw [this]; exact hmem2_21 1 (1 + c)
        · by_cases hb1 : b = 1
          · subst hb1
            simpa [mul_assoc] using hlemmaA 1 c
          · -- b ≥ 2, so N = b + 1 ≥ 3
            have hu : ∀ j, j + 3 ≤ b + 1 →
                ∑ t ∈ Finset.range 4,
                  ((-1 : k) ^ t * qBinom vy 3 t) •
                    (y ^ (b + 1 - (j + t)) * x * y ^ (j + t) * x ^ c) = 0 := by
              intro j hj
              have h0' := congrArg (· * x ^ c) (word_serre_shift hsy (b + 1) j hj)
              rw [zero_mul, Finset.sum_mul] at h0'
              simpa only [Algebra.smul_mul_assoc] using h0'
            have hres := serre_span_3
              (u := fun t => y ^ (b + 1 - t) * x * y ^ t * x ^ c)
              (v := vy) hvy0 hvyn hu (N := b + 1) (S := W)
              ![0, 1, b + 1]
              (by intro i; fin_cases i <;> simp)
              (by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> dsimp at h <;> omega)
              (by
                intro i; fin_cases i
                · -- j = 0: y^(b+1) * x * y^0 * x^c
                  dsimp
                  have : y ^ (b + 1) * x * y ^ 0 * x ^ c = y ^ (b + 1) * x ^ (1 + c) := by
                    simp [pow_add, mul_assoc]
                  rw [this]; exact hmem2_21 (b + 1) (1 + c)
                · -- j = 1: y^b * x * y * x^c
                  simpa using hlemmaA b c
                · -- j = b + 1: x * y^(b+1) * x^c
                  simpa using hmem3_121 1 (b + 1) c)
              (j₀ := b) (by omega)
            have hsub : b + 1 - b = 1 := by omega
            simpa [hsub, mul_assoc] using hres
      · have hpush := serre2_push_left hvx0 hvxn hsx (W := W) (a := a + 1) (by omega)
          (y ^ b * x ^ c)
          (by
            have : x ^ (a + 1) * y * (y ^ b * x ^ c) = x ^ (a + 1) * y ^ (1 + b) * x ^ c := by
              simp [pow_add, mul_assoc]
            rw [this]; exact hmem3_121 (a + 1) (1 + b) c)
          (by
            have : x * y * x ^ (a + 1 - 1) * (y ^ b * x ^ c) =
                x * (y * x ^ a * y ^ b * x ^ c) := by
              rw [show a + 1 - 1 = a by omega]; simp only [mul_assoc]
            rw [this]; exact hleftX _ (ih b c))
        simpa only [mul_assoc] using hpush
  apply le_antisymm
  · exact mul_le_adjoin_pair
      (mul_le_adjoin_pair
        (mul_le_adjoin_pair (subAlg_le_adjoin_left x y) (subAlg_le_adjoin_right x y))
        (subAlg_le_adjoin_left x y))
      (subAlg_le_adjoin_right x y)
  · refine adjoin_pair_le_of_left_closed (by simpa using hmem4 0 0 0 0) hleftX ?_
    have hrpow : ∀ n (t : R), t ∈ W → t * y ^ n ∈ W := by
      intro n
      induction n with
      | zero => intro t ht; simpa using ht
      | succ n ihn =>
        intro t ht; rw [pow_succ, ← mul_assoc]; exact hrightY _ (ihn t ht)
    intro w hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro u1 hu1 u4 hu4
      refine Submodule.mul_induction_on hu1 ?_ ?_
      · intro u2 hu2 u3 hu3
        refine Submodule.mul_induction_on hu2 ?_ ?_
        · intro p hp q hq
          rw [subAlg_eq_span_pow] at hp hq hu3 hu4
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
          · rintro _ ⟨a, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
            · rintro _ ⟨b, rfl⟩
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hu3
              · rintro _ ⟨c, rfl⟩
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hu4
                · rintro _ ⟨d, rfl⟩
                  have hprod : y * (x ^ a * y ^ b * x ^ c * y ^ d) =
                      (y * x ^ a * y ^ b * x ^ c) * y ^ d := by simp only [mul_assoc]
                  rw [hprod]
                  exact hrpow d _ (hkey a b c)
                · simp
                · intro s t _ _ hs ht; rw [mul_add, mul_add]; exact W.add_mem hs ht
                · intro s' t _ ht
                  rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm]; exact W.smul_mem s' ht
              · simp
              · intro s t _ _ hs ht; rw [mul_add, add_mul, mul_add]; exact W.add_mem hs ht
              · intro s' t _ ht
                rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
                exact W.smul_mem s' ht
            · simp
            · intro s t _ _ hs ht
              rw [mul_add, add_mul, add_mul, mul_add]; exact W.add_mem hs ht
            · intro s' t _ ht
              rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm]
              exact W.smul_mem s' ht
          · simp
          · intro s t _ _ hs ht
            rw [add_mul, add_mul, add_mul, mul_add]; exact W.add_mem hs ht
          · intro s' t _ ht
            rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm]
            exact W.smul_mem s' ht
        · intro s t hs ht; rw [add_mul, add_mul, mul_add]; exact W.add_mem hs ht
      · intro s t hs ht; rw [add_mul, mul_add]; exact W.add_mem hs ht
    · intro s t hs ht; rw [mul_add]; exact W.add_mem hs ht

/-! #### Rank-2 case `G_2` (`m_x = 2, m_y = 4`) -/

private lemma rank2_G2_lemmaA {vx : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (p r a₂ b₂ a₃ : ℕ) (hr : 1 ≤ r) :
    y ^ p * x ^ r * y * x ^ a₂ * y ^ b₂ * x ^ a₃ ∈
      subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
        subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y := by
  set W : Submodule k R :=
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
      subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y
  have hmem4_2121 : ∀ b₁ a₂' b₂' a₃' : ℕ, y ^ b₁ * x ^ a₂' * y ^ b₂' * x ^ a₃' ∈ W :=
    fun b₁ a₂' b₂' a₃' => by
      have h := Submodule.mul_mem_mul
        (Submodule.mul_mem_mul
          (Submodule.mul_mem_mul
            (Submodule.mul_mem_mul
              (Submodule.mul_mem_mul (pow_mem_subAlg (k := k) x 0) (pow_mem_subAlg (k := k) y b₁))
              (pow_mem_subAlg (k := k) x a₂'))
            (pow_mem_subAlg (k := k) y b₂'))
          (pow_mem_subAlg (k := k) x a₃'))
        (pow_mem_subAlg (k := k) y 0)
      simpa using h
  by_cases ha₂ : a₂ = 0
  · subst ha₂
    have : y ^ p * x ^ r * y * x ^ 0 * y ^ b₂ * x ^ a₃ =
        y ^ p * x ^ r * y ^ (1 + b₂) * x ^ a₃ := by simp [pow_add, mul_assoc]
    rw [this]; exact hmem4_2121 p r (1 + b₂) a₃
  · have := serre2_collapse_mid (v := vx) hvx0 hvxn hsx (W := W)
      (l := y ^ p) (r := y ^ b₂ * x ^ a₃) (p := r) (q := a₂) hr (by omega)
      (by
        have : y ^ p * (x ^ (r + a₂) * y) * (y ^ b₂ * x ^ a₃) =
            y ^ p * x ^ (r + a₂) * y ^ (1 + b₂) * x ^ a₃ := by simp [pow_add, mul_assoc]
        rw [this]; exact hmem4_2121 p (r + a₂) (1 + b₂) a₃)
      (by
        have : y ^ p * (y * x ^ (r + a₂)) * (y ^ b₂ * x ^ a₃) =
            y ^ (p + 1) * x ^ (r + a₂) * y ^ b₂ * x ^ a₃ := by
          have hy : y ^ p * y = y ^ (p + 1) := (pow_succ y p).symm
          calc y ^ p * (y * x ^ (r + a₂)) * (y ^ b₂ * x ^ a₃)
              = (y ^ p * y) * x ^ (r + a₂) * y ^ b₂ * x ^ a₃ := by simp only [mul_assoc]
            _ = y ^ (p + 1) * x ^ (r + a₂) * y ^ b₂ * x ^ a₃ := by rw [hy]
        rw [this]; exact hmem4_2121 (p + 1) (r + a₂) b₂ a₃)
    simpa only [mul_assoc] using this

private lemma rank2_G2_lemmaB {vx vy : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    (hvy0 : vy ≠ 0) (hvyn : ∀ n : ℕ, 0 < n → vy ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (hsy : ∑ r ∈ Finset.range 5, ((-1 : k) ^ r * qBinom vy 4 r) • (y ^ (4 - r) * x * y ^ r) = 0)
    (a₂ p r b₂ a₃ : ℕ) (hr : 1 ≤ r) :
    y ^ p * x ^ r * y ^ 2 * x ^ a₂ * y ^ b₂ * x ^ a₃ ∈
      subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
        subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y := by
  set W : Submodule k R :=
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
      subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y
  have hmem5_21212 : ∀ b₁ a₂' b₂' a₃' b₃' : ℕ,
      y ^ b₁ * x ^ a₂' * y ^ b₂' * x ^ a₃' * y ^ b₃' ∈ W := fun b₁ a₂' b₂' a₃' b₃' => by
    have h := Submodule.mul_mem_mul
      (Submodule.mul_mem_mul
        (Submodule.mul_mem_mul
          (Submodule.mul_mem_mul
            (Submodule.mul_mem_mul (pow_mem_subAlg (k := k) x 0) (pow_mem_subAlg (k := k) y b₁))
            (pow_mem_subAlg (k := k) x a₂'))
          (pow_mem_subAlg (k := k) y b₂'))
        (pow_mem_subAlg (k := k) x a₃'))
      (pow_mem_subAlg (k := k) y b₃')
    simpa using h
  have hmem4_2121 : ∀ b₁ a₂' b₂' a₃' : ℕ, y ^ b₁ * x ^ a₂' * y ^ b₂' * x ^ a₃' ∈ W :=
    fun b₁ a₂' b₂' a₃' => by simpa using hmem5_21212 b₁ a₂' b₂' a₃' 0
  induction a₂ generalizing p r b₂ a₃ with
  | zero =>
    have : y ^ p * x ^ r * y ^ 2 * x ^ 0 * y ^ b₂ * x ^ a₃ =
        y ^ p * x ^ r * y ^ (2 + b₂) * x ^ a₃ := by simp [pow_add, mul_assoc]
    rw [this]; exact hmem4_2121 p r (2 + b₂) a₃
  | succ a₂ ih =>
    by_cases ha₂ : a₂ = 0
    · subst ha₂
      by_cases hb0 : b₂ = 0
      · subst hb0
        have : y ^ p * x ^ r * y ^ 2 * x ^ 1 * y ^ 0 * x ^ a₃ =
            y ^ p * x ^ r * y ^ 2 * x ^ (1 + a₃) := by simp [pow_add, mul_assoc]
        rw [this]; exact hmem4_2121 p r 2 (1 + a₃)
      · by_cases hb1 : b₂ = 1
        · subst hb1
          by_cases ha3 : a₃ = 0
          · subst ha3
            simpa [mul_assoc] using hmem5_21212 p r 2 1 1
          · have := serre2_collapse_mid (v := vx) hvx0 hvxn hsx (W := W)
              (l := y ^ p * x ^ r * y ^ 2) (r := 1) (p := 1) (q := a₃)
              (by omega) (by omega)
              (by simpa [mul_assoc] using hmem5_21212 p r 2 (1 + a₃) 1)
              (by
                have h3 : y ^ 2 * y = y ^ 3 := (pow_succ y 2).symm
                have : y ^ p * x ^ r * y ^ 2 * (y * x ^ (1 + a₃)) * 1 =
                    y ^ p * x ^ r * y ^ 3 * x ^ (1 + a₃) := by
                  calc y ^ p * x ^ r * y ^ 2 * (y * x ^ (1 + a₃)) * 1
                      = y ^ p * x ^ r * (y ^ 2 * y) * x ^ (1 + a₃) := by
                        simp only [mul_assoc, mul_one]
                    _ = y ^ p * x ^ r * y ^ 3 * x ^ (1 + a₃) := by rw [h3]
                rw [this]; exact hmem4_2121 p r 3 (1 + a₃))
            simpa [mul_assoc] using this
        · have hu : ∀ j, j + 4 ≤ b₂ + 2 →
              ∑ t ∈ Finset.range 5,
                ((-1 : k) ^ t * qBinom vy 4 t) •
                  (y ^ p * x ^ r * (y ^ (b₂ + 2 - (j + t)) * x * y ^ (j + t)) * x ^ a₃) = 0 := by
            intro j hj
            have h0' := congrArg (fun z => y ^ p * x ^ r * z * x ^ a₃)
              (word_serre_shift hsy (b₂ + 2) j hj)
            rw [mul_zero, zero_mul, Finset.mul_sum, Finset.sum_mul] at h0'
            simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using h0'
          have hres := serre_span_4
            (u := fun t => y ^ p * x ^ r * (y ^ (b₂ + 2 - t) * x * y ^ t) * x ^ a₃)
            (v := vy) hvy0 hvyn hu (N := b₂ + 2) (S := W)
            ![0, 1, b₂ + 1, b₂ + 2]
            (by intro i; fin_cases i <;> dsimp <;> omega)
            (by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> dsimp at h <;> omega)
            (by
              intro i; fin_cases i
              · dsimp
                have : y ^ p * x ^ r * (y ^ (b₂ + 2) * x * y ^ 0) * x ^ a₃ =
                    y ^ p * x ^ r * y ^ (b₂ + 2) * x ^ (1 + a₃) := by
                  simp [pow_add, mul_assoc]
                rw [this]; exact hmem4_2121 p r (b₂ + 2) (1 + a₃)
              · by_cases ha3 : a₃ = 0
                · subst ha3
                  simpa [mul_assoc] using hmem5_21212 p r (b₂ + 1) 1 1
                · have hcol := serre2_collapse_mid (v := vx) hvx0 hvxn hsx (W := W)
                    (l := y ^ p * x ^ r * y ^ (b₂ + 1)) (r := 1) (p := 1) (q := a₃)
                    (by omega) (by omega)
                    (by simpa [mul_assoc] using hmem5_21212 p r (b₂ + 1) (1 + a₃) 1)
                    (by
                      have hy2 : y ^ (b₂ + 1) * y = y ^ (b₂ + 2) := (pow_succ y (b₂ + 1)).symm
                      have : y ^ p * x ^ r * y ^ (b₂ + 1) * (y * x ^ (1 + a₃)) * 1 =
                          y ^ p * x ^ r * y ^ (b₂ + 2) * x ^ (1 + a₃) := by
                        calc y ^ p * x ^ r * y ^ (b₂ + 1) * (y * x ^ (1 + a₃)) * 1
                            = y ^ p * x ^ r * (y ^ (b₂ + 1) * y) * x ^ (1 + a₃) := by
                              simp only [mul_assoc, mul_one]
                          _ = y ^ p * x ^ r * y ^ (b₂ + 2) * x ^ (1 + a₃) := by rw [hy2]
                      rw [this]; exact hmem4_2121 p r (b₂ + 2) (1 + a₃))
                  have hsub1 : b₂ + 2 - 1 = b₂ + 1 := by omega
                  simpa [hsub1, mul_assoc] using hcol
              · have hsub2 : b₂ + 2 - (b₂ + 1) = 1 := by omega
                have hA : y ^ p * x ^ r * y * x ^ 1 * y ^ (b₂ + 1) * x ^ a₃ ∈ W :=
                  rank2_G2_lemmaA hvx0 hvxn hsx p r 1 (b₂ + 1) a₃ hr
                simpa [hsub2, mul_assoc] using hA
              · dsimp
                rw [Nat.sub_self]
                have hx2 : x ^ r * x = x ^ (r + 1) := (pow_succ x r).symm
                have : y ^ p * x ^ r * (y ^ 0 * x * y ^ (b₂ + 2)) * x ^ a₃ =
                    y ^ p * x ^ (r + 1) * y ^ (b₂ + 2) * x ^ a₃ := by
                  calc y ^ p * x ^ r * (y ^ 0 * x * y ^ (b₂ + 2)) * x ^ a₃
                      = y ^ p * (x ^ r * x) * y ^ (b₂ + 2) * x ^ a₃ := by
                        simp only [pow_zero, one_mul, mul_assoc]
                    _ = y ^ p * x ^ (r + 1) * y ^ (b₂ + 2) * x ^ a₃ := by rw [hx2]
                rw [this]; exact hmem4_2121 p (r + 1) (b₂ + 2) a₃)
            (j₀ := b₂) (by omega)
          have hsub : b₂ + 2 - b₂ = 2 := by omega
          simpa [hsub, mul_assoc] using hres
    · have hu : ∀ j, j + 2 ≤ a₂ + 1 →
          ∑ t ∈ Finset.range 3,
            ((-1 : k) ^ t * qBinom vx 2 t) •
              (y ^ p * x ^ r * y *
                (x ^ (a₂ + 1 - (j + t)) * y * x ^ (j + t)) * (y ^ b₂ * x ^ a₃)) = 0 := by
        intro j hj
        have h0' := congrArg (fun z => y ^ p * x ^ r * y * z * (y ^ b₂ * x ^ a₃))
          (word_serre_shift hsx (a₂ + 1) j hj)
        rw [mul_zero, zero_mul, Finset.mul_sum, Finset.sum_mul] at h0'
        simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using h0'
      have hres := serre_span_2
        (u := fun t => y ^ p * x ^ r * y * (x ^ (a₂ + 1 - t) * y * x ^ t) * (y ^ b₂ * x ^ a₃))
        (v := vx) hvx0 hvxn hu (N := a₂ + 1) (S := W)
        (a := 0) (b := a₂) (j₀ := a₂ + 1) (by omega) (by omega) (by omega) (le_refl _)
        (by
          dsimp only [Nat.sub_zero]
          have : y ^ p * x ^ r * y * (x ^ (a₂ + 1) * y * x ^ 0) * (y ^ b₂ * x ^ a₃) =
              y ^ p * x ^ r * y * x ^ (a₂ + 1) * y ^ (1 + b₂) * x ^ a₃ := by
            simp [pow_add, mul_assoc]
          rw [this]; exact rank2_G2_lemmaA hvx0 hvxn hsx p r (a₂ + 1) (1 + b₂) a₃ hr)
        (by
          have hcol := serre2_collapse_mid (v := vx) hvx0 hvxn hsx (W := W)
            (l := y ^ p) (r := y * x ^ a₂ * y ^ b₂ * x ^ a₃) (p := r) (q := 1) hr (by omega)
            (by
              have : y ^ p * (x ^ (r + 1) * y) * (y * x ^ a₂ * y ^ b₂ * x ^ a₃) =
                  y ^ p * x ^ (r + 1) * y ^ 2 * x ^ a₂ * y ^ b₂ * x ^ a₃ := by
                rw [sq]; simp only [mul_assoc]
              rw [this]; exact ih p (r + 1) b₂ a₃ (by omega))
            (by
              have hy : y ^ p * y = y ^ (p + 1) := (pow_succ y p).symm
              have : y ^ p * (y * x ^ (r + 1)) * (y * x ^ a₂ * y ^ b₂ * x ^ a₃) =
                  y ^ (p + 1) * x ^ (r + 1) * y * x ^ a₂ * y ^ b₂ * x ^ a₃ := by
                calc y ^ p * (y * x ^ (r + 1)) * (y * x ^ a₂ * y ^ b₂ * x ^ a₃)
                    = (y ^ p * y) * x ^ (r + 1) * y * x ^ a₂ * y ^ b₂ * x ^ a₃ := by
                      simp only [mul_assoc]
                  _ = y ^ (p + 1) * x ^ (r + 1) * y * x ^ a₂ * y ^ b₂ * x ^ a₃ := by rw [hy]
              rw [this]; exact rank2_G2_lemmaA hvx0 hvxn hsx (p + 1) (r + 1) a₂ b₂ a₃ (by omega))
          have hsub : a₂ + 1 - a₂ = 1 := by omega
          simpa [hsub, mul_assoc] using hcol)
      rw [Nat.sub_self] at hres
      have hsq : y ^ p * x ^ r * y * (x ^ 0 * y * x ^ (a₂ + 1)) * (y ^ b₂ * x ^ a₃) =
          y ^ p * x ^ r * y ^ 2 * x ^ (a₂ + 1) * y ^ b₂ * x ^ a₃ := by
        rw [pow_zero, one_mul, sq]; simp only [mul_assoc]
      exact hsq ▸ hres

private lemma rank2_G2_key {vx vy : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    (hvy0 : vy ≠ 0) (hvyn : ∀ n : ℕ, 0 < n → vy ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (hsy : ∑ r ∈ Finset.range 5, ((-1 : k) ^ r * qBinom vy 4 r) • (y ^ (4 - r) * x * y ^ r) = 0)
    (a₁ b₁ a₂ b₂ a₃ : ℕ) :
    y * x ^ a₁ * y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃ ∈
      subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
        subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y := by
  set W : Submodule k R :=
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
      subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y
  have hmem5_12121 : ∀ a₁' b₁' a₂' b₂' a₃' : ℕ,
      x ^ a₁' * y ^ b₁' * x ^ a₂' * y ^ b₂' * x ^ a₃' ∈ W := fun a₁' b₁' a₂' b₂' a₃' => by
    have h := Submodule.mul_mem_mul
      (Submodule.mul_mem_mul
        (Submodule.mul_mem_mul
          (Submodule.mul_mem_mul
            (Submodule.mul_mem_mul (pow_mem_subAlg (k := k) x a₁') (pow_mem_subAlg (k := k) y b₁'))
            (pow_mem_subAlg (k := k) x a₂'))
          (pow_mem_subAlg (k := k) y b₂'))
        (pow_mem_subAlg (k := k) x a₃'))
      (pow_mem_subAlg (k := k) y 0)
    simpa using h
  have hmem4_2121 : ∀ b₁' a₂' b₂' a₃' : ℕ, y ^ b₁' * x ^ a₂' * y ^ b₂' * x ^ a₃' ∈ W :=
    fun b₁' a₂' b₂' a₃' => by simpa using hmem5_12121 0 b₁' a₂' b₂' a₃'
  have hleftX : ∀ w ∈ W, x * w ∈ W := by
    intro w hw
    have : W = subAlg (k := k) x * (subAlg (k := k) y * subAlg (k := k) x *
        subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y) := by
      simp only [W, mul_assoc]
    rw [this] at hw ⊢
    exact word_mem_mul_left_subAlg x hw
  induction a₁ generalizing b₁ a₂ b₂ a₃ with
  | zero =>
    have : y * x ^ 0 * y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃ =
        y ^ (1 + b₁) * x ^ a₂ * y ^ b₂ * x ^ a₃ := by simp [pow_add, mul_assoc]
    rw [this]; exact hmem4_2121 (1 + b₁) a₂ b₂ a₃
  | succ a₁ ih =>
    by_cases ha₁ : a₁ = 0
    · subst ha₁
      by_cases hb0 : b₁ = 0
      · subst hb0
        have : y * x ^ 1 * y ^ 0 * x ^ a₂ * y ^ b₂ * x ^ a₃ =
            y ^ 1 * x ^ (1 + a₂) * y ^ b₂ * x ^ a₃ := by simp [pow_add, mul_assoc]
        rw [this]; exact hmem4_2121 1 (1 + a₂) b₂ a₃
      · by_cases hb1 : b₁ = 1
        · subst hb1
          have hA : y ^ 1 * x ^ 1 * y * x ^ a₂ * y ^ b₂ * x ^ a₃ ∈ W :=
            rank2_G2_lemmaA hvx0 hvxn hsx 1 1 a₂ b₂ a₃ (by omega)
          simpa [mul_assoc] using hA
        · by_cases hb2 : b₁ = 2
          · subst hb2
            have hB : y ^ 1 * x ^ 1 * y ^ 2 * x ^ a₂ * y ^ b₂ * x ^ a₃ ∈ W :=
              rank2_G2_lemmaB hvx0 hvxn hvy0 hvyn hsx hsy a₂ 1 1 b₂ a₃ (by omega)
            simpa [mul_assoc] using hB
          · have hu : ∀ j, j + 4 ≤ b₁ + 1 →
                ∑ t ∈ Finset.range 5,
                  ((-1 : k) ^ t * qBinom vy 4 t) •
                    (y ^ (b₁ + 1 - (j + t)) * x * y ^ (j + t) * (x ^ a₂ * y ^ b₂ * x ^ a₃)) =
                0 := by
              intro j hj
              have h0' := congrArg (· * (x ^ a₂ * y ^ b₂ * x ^ a₃))
                (word_serre_shift hsy (b₁ + 1) j hj)
              rw [zero_mul, Finset.sum_mul] at h0'
              simpa only [Algebra.smul_mul_assoc] using h0'
            have hres := serre_span_4
              (u := fun t => y ^ (b₁ + 1 - t) * x * y ^ t * (x ^ a₂ * y ^ b₂ * x ^ a₃))
              (v := vy) hvy0 hvyn hu (N := b₁ + 1) (S := W)
              ![0, 1, 2, b₁ + 1]
              (by intro i; fin_cases i <;> dsimp <;> omega)
              (by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> dsimp at h <;> omega)
              (by
                intro i; fin_cases i
                · dsimp
                  have : y ^ (b₁ + 1) * x * y ^ 0 * (x ^ a₂ * y ^ b₂ * x ^ a₃) =
                      y ^ (b₁ + 1) * x ^ (1 + a₂) * y ^ b₂ * x ^ a₃ := by
                    simp [pow_add, mul_assoc]
                  rw [this]; exact hmem4_2121 (b₁ + 1) (1 + a₂) b₂ a₃
                · have hA : y ^ b₁ * x ^ 1 * y * x ^ a₂ * y ^ b₂ * x ^ a₃ ∈ W :=
                    rank2_G2_lemmaA hvx0 hvxn hsx b₁ 1 a₂ b₂ a₃ (by omega)
                  simpa [mul_assoc] using hA
                · have hsub2 : b₁ + 1 - 2 = b₁ - 1 := by omega
                  have hB : y ^ (b₁ - 1) * x ^ 1 * y ^ 2 * x ^ a₂ * y ^ b₂ * x ^ a₃ ∈ W :=
                    rank2_G2_lemmaB hvx0 hvxn hvy0 hvyn hsx hsy a₂ (b₁ - 1) 1 b₂ a₃ (by omega)
                  simpa [hsub2, mul_assoc] using hB
                · simpa [mul_assoc] using hmem5_12121 1 (b₁ + 1) a₂ b₂ a₃)
              (j₀ := b₁) (by omega)
            have hsub : b₁ + 1 - b₁ = 1 := by omega
            simpa [hsub, mul_assoc] using hres
    · have hpush := serre2_push_left hvx0 hvxn hsx (W := W) (a := a₁ + 1) (by omega)
        (y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃)
        (by
          have : x ^ (a₁ + 1) * y * (y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃) =
              x ^ (a₁ + 1) * y ^ (1 + b₁) * x ^ a₂ * y ^ b₂ * x ^ a₃ := by
            simp [pow_add, mul_assoc]
          rw [this]; exact hmem5_12121 (a₁ + 1) (1 + b₁) a₂ b₂ a₃)
        (by
          have : x * y * x ^ (a₁ + 1 - 1) * (y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃) =
              x * (y * x ^ a₁ * y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃) := by
            rw [show a₁ + 1 - 1 = a₁ by omega]; simp only [mul_assoc]
          rw [this]; exact hleftX _ (ih b₁ a₂ b₂ a₃))
      simpa only [mul_assoc] using hpush

private lemma rank2_G2 {vx vy : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    (hvy0 : vy ≠ 0) (hvyn : ∀ n : ℕ, 0 < n → vy ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (hsy : ∑ r ∈ Finset.range 5, ((-1 : k) ^ r * qBinom vy 4 r) • (y ^ (4 - r) * x * y ^ r) = 0) :
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
      subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y =
      (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
  set W : Submodule k R :=
    subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x *
      subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y
  have hmem6 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
      x ^ a₁ * y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃ * y ^ b₃ ∈ W := fun a₁ b₁ a₂ b₂ a₃ b₃ =>
    Submodule.mul_mem_mul
      (Submodule.mul_mem_mul
        (Submodule.mul_mem_mul
          (Submodule.mul_mem_mul
            (Submodule.mul_mem_mul (pow_mem_subAlg x a₁) (pow_mem_subAlg y b₁))
            (pow_mem_subAlg x a₂))
          (pow_mem_subAlg y b₂))
        (pow_mem_subAlg x a₃))
      (pow_mem_subAlg y b₃)
  have hleftX : ∀ w ∈ W, x * w ∈ W := by
    intro w hw
    have : W = subAlg (k := k) x * (subAlg (k := k) y * subAlg (k := k) x *
        subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y) := by
      simp only [W, mul_assoc]
    rw [this] at hw ⊢
    exact word_mem_mul_left_subAlg x hw
  have hrightY : ∀ w ∈ W, w * y ∈ W := fun w hw => word_mem_mul_right_subAlg y hw
  have hkey := rank2_G2_key hvx0 hvxn hvy0 hvyn hsx hsy
  apply le_antisymm
  · exact mul_le_adjoin_pair
      (mul_le_adjoin_pair
        (mul_le_adjoin_pair
          (mul_le_adjoin_pair
            (mul_le_adjoin_pair (subAlg_le_adjoin_left x y) (subAlg_le_adjoin_right x y))
            (subAlg_le_adjoin_left x y))
          (subAlg_le_adjoin_right x y))
        (subAlg_le_adjoin_left x y))
      (subAlg_le_adjoin_right x y)
  · refine adjoin_pair_le_of_left_closed (by simpa using hmem6 0 0 0 0 0 0) hleftX ?_
    have hrpow : ∀ n (t : R), t ∈ W → t * y ^ n ∈ W := by
      intro n
      induction n with
      | zero => intro t ht; simpa using ht
      | succ n ihn =>
        intro t ht; rw [pow_succ, ← mul_assoc]; exact hrightY _ (ihn t ht)
    intro w hw
    -- Decompose W = (((((subAlg x * subAlg y) * subAlg x) * subAlg y) * subAlg x) * subAlg y)
    have hmul_span : ∀ {M₁ M₂ : Submodule k R} {P : R → Prop},
        (∀ u v, u ∈ M₁ → v ∈ M₂ → P (u * v)) →
        (∀ u v, P u → P v → P (u + v)) →
        P 0 → ∀ z ∈ M₁ * M₂, P z := by
      intro M₁ M₂ P hmul hadd _ z hz
      exact Submodule.mul_induction_on hz (fun a ha b hb => hmul a b ha hb)
        (fun a b ha hb => hadd a b ha hb)
    have hstep1 : ∀ (a₁ b₁ a₂ b₂ a₃ : ℕ) z, z ∈ subAlg (k := k) y →
        y * (x ^ a₁ * y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃ * z) ∈ W := by
      intro a₁ b₁ a₂ b₂ a₃ z hz
      rw [subAlg_eq_span_pow] at hz
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [mul_add, mul_add]; exact W.add_mem hu hv)
        (fun c u _ hu => by
          rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm]; exact W.smul_mem c hu) hz
      rintro _ ⟨b₃, rfl⟩
      have : y * (x ^ a₁ * y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃ * y ^ b₃) =
          (y * x ^ a₁ * y ^ b₁ * x ^ a₂ * y ^ b₂ * x ^ a₃) * y ^ b₃ := by simp only [mul_assoc]
      rw [this]; exact hrpow b₃ _ (hkey a₁ b₁ a₂ b₂ a₃)
    have hstep2 : ∀ (a₁ b₁ a₂ b₂ : ℕ) u z, u ∈ subAlg (k := k) x → z ∈ subAlg (k := k) y →
        y * (x ^ a₁ * y ^ b₁ * x ^ a₂ * y ^ b₂ * u * z) ∈ W := by
      intro a₁ b₁ a₂ b₂ u z hu hz
      rw [subAlg_eq_span_pow] at hu
      refine Submodule.span_induction ?_ (by simp)
        (fun s t _ _ hs ht => by rw [mul_add, add_mul, mul_add]; exact W.add_mem hs ht)
        (fun c s _ hs => by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          exact W.smul_mem c hs) hu
      rintro _ ⟨a₃, rfl⟩; exact hstep1 a₁ b₁ a₂ b₂ a₃ z hz
    have hstep3 : ∀ (a₁ b₁ a₂ : ℕ) v u z, v ∈ subAlg (k := k) y →
        u ∈ subAlg (k := k) x → z ∈ subAlg (k := k) y →
        y * (x ^ a₁ * y ^ b₁ * x ^ a₂ * v * u * z) ∈ W := by
      intro a₁ b₁ a₂ v u z hv hu hz
      rw [subAlg_eq_span_pow] at hv
      refine Submodule.span_induction ?_ (by simp)
        (fun s t _ _ hs ht => by rw [mul_add, add_mul, add_mul, mul_add]; exact W.add_mem hs ht)
        (fun c s _ hs => by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm]
          exact W.smul_mem c hs) hv
      rintro _ ⟨b₂, rfl⟩; exact hstep2 a₁ b₁ a₂ b₂ u z hu hz
    have hstep4 : ∀ (a₁ b₁ : ℕ) t v u z, t ∈ subAlg (k := k) x → v ∈ subAlg (k := k) y →
        u ∈ subAlg (k := k) x → z ∈ subAlg (k := k) y →
        y * (x ^ a₁ * y ^ b₁ * t * v * u * z) ∈ W := by
      intro a₁ b₁ t v u z ht hv hu hz
      rw [subAlg_eq_span_pow] at ht
      refine Submodule.span_induction ?_ (by simp)
        (fun s s' _ _ hs hs' => by
          rw [mul_add, add_mul, add_mul, add_mul, mul_add]; exact W.add_mem hs hs')
        (fun c s _ hs => by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          exact W.smul_mem c hs) ht
      rintro _ ⟨a₂, rfl⟩; exact hstep3 a₁ b₁ a₂ v u z hv hu hz
    have hstep5 : ∀ (a₁ : ℕ) q t v u z, q ∈ subAlg (k := k) y → t ∈ subAlg (k := k) x →
        v ∈ subAlg (k := k) y → u ∈ subAlg (k := k) x → z ∈ subAlg (k := k) y →
        y * (x ^ a₁ * q * t * v * u * z) ∈ W := by
      intro a₁ q t v u z hq ht hv hu hz
      rw [subAlg_eq_span_pow] at hq
      refine Submodule.span_induction ?_ (by simp)
        (fun s s' _ _ hs hs' => by
          rw [mul_add, add_mul, add_mul, add_mul, add_mul, mul_add]; exact W.add_mem hs hs')
        (fun c s _ hs => by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          exact W.smul_mem c hs) hq
      rintro _ ⟨b₁, rfl⟩; exact hstep4 a₁ b₁ t v u z ht hv hu hz
    have hstep6 : ∀ p q t v u z, p ∈ subAlg (k := k) x → q ∈ subAlg (k := k) y →
        t ∈ subAlg (k := k) x → v ∈ subAlg (k := k) y → u ∈ subAlg (k := k) x →
        z ∈ subAlg (k := k) y →
        y * (p * q * t * v * u * z) ∈ W := by
      intro p q t v u z hp hq ht hv hu hz
      rw [subAlg_eq_span_pow] at hp
      refine Submodule.span_induction ?_ (by simp)
        (fun s s' _ _ hs hs' => by
          rw [add_mul, add_mul, add_mul, add_mul, add_mul, mul_add]; exact W.add_mem hs hs')
        (fun c s _ hs => by
          rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          exact W.smul_mem c hs) hp
      rintro _ ⟨a₁, rfl⟩; exact hstep5 a₁ q t v u z hq ht hv hu hz
    refine hmul_span (P := fun z => y * z ∈ W) ?_
      (fun u v hu hv => by rw [mul_add]; exact W.add_mem hu hv) (by simp) w hw
    intro w5 z hw5 hz
    refine hmul_span (P := fun w5 => y * (w5 * z) ∈ W) ?_
      (fun u v hu hv => by rw [add_mul, mul_add]; exact W.add_mem hu hv) (by simp) w5 hw5
    intro w4 u hw4 hu
    refine hmul_span (P := fun w4 => y * (w4 * u * z) ∈ W) ?_
      (fun a b ha hb => by rw [add_mul, add_mul, mul_add]; exact W.add_mem ha hb) (by simp) w4 hw4
    intro w3 v hw3 hv
    refine hmul_span (P := fun w3 => y * (w3 * v * u * z) ∈ W) ?_
      (fun a b ha hb => by rw [add_mul, add_mul, add_mul, mul_add]; exact W.add_mem ha hb)
      (by simp) w3 hw3
    intro w2 t hw2 ht
    refine hmul_span (P := fun w2 => y * (w2 * t * v * u * z) ∈ W) ?_
      (fun a b ha hb => by
        rw [add_mul, add_mul, add_mul, add_mul, mul_add]; exact W.add_mem ha hb)
      (by simp) w2 hw2
    intro p q hp hq
    exact hstep6 p q t v u z hp hq ht hv hu hz

/-! #### Reversing rank-2 products via `MulOpposite` -/

private lemma qBinom_symm_2 {v : k} :
    ∀ r ≤ 2, qBinom v 2 (2 - r) = qBinom v 2 r := by
  intro r hr
  interval_cases r <;> simp [qBinom]

private lemma qBinom_symm_3 {v : k} (hv : v ≠ 0) :
    ∀ r ≤ 3, qBinom v 3 (3 - r) = qBinom v 3 r := by
  intro r hr
  interval_cases r
  · simp [qBinom_3_0, qBinom_3_3]
  · simp [qBinom_3_1 hv, qBinom_3_2 hv]
  · simp [qBinom_3_1 hv, qBinom_3_2 hv]
  · simp [qBinom_3_0, qBinom_3_3]

private lemma qBinom_symm_4 {v : k} (hv : v ≠ 0) :
    ∀ r ≤ 4, qBinom v 4 (4 - r) = qBinom v 4 r := by
  intro r hr
  interval_cases r
  · simp [qBinom_4_0, qBinom_4_4]
  · simp [qBinom_4_1 hv, qBinom_4_3 hv]
  · simp [qBinom_4_2 hv]
  · simp [qBinom_4_1 hv, qBinom_4_3 hv]
  · simp [qBinom_4_0, qBinom_4_4]

private lemma serre_mulOpposite {v : k} {m : ℕ} {x y : R}
    (hsym : ∀ r ≤ m, qBinom v m (m - r) = qBinom v m r)
    (hs : ∑ r ∈ Finset.range (m + 1),
      ((-1 : k) ^ r * qBinom v m r) • (x ^ (m - r) * y * x ^ r) = 0) :
    ∑ r ∈ Finset.range (m + 1),
      ((-1 : k) ^ r * qBinom v m r) •
        ((MulOpposite.op x) ^ (m - r) * MulOpposite.op y * (MulOpposite.op x) ^ r) = 0 := by
  have hop := congrArg (MulOpposite.opLinearEquiv k) hs
  rw [map_zero, map_sum] at hop
  have hop' : ∑ r ∈ Finset.range (m + 1),
      ((-1 : k) ^ r * qBinom v m r) •
        ((MulOpposite.op x) ^ r * MulOpposite.op y * (MulOpposite.op x) ^ (m - r)) = 0 := by
    rw [← hop]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul]
    change _ = ((-1 : k) ^ r * qBinom v m r) • MulOpposite.op (x ^ (m - r) * y * x ^ r)
    rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_pow, MulOpposite.op_pow, mul_assoc]
  rw [← Finset.sum_range_reflect] at hop'
  have hfactor : ((-1 : k) ^ m) •
      (∑ r ∈ Finset.range (m + 1),
        ((-1 : k) ^ r * qBinom v m r) •
          ((MulOpposite.op x) ^ (m - r) * MulOpposite.op y * (MulOpposite.op x) ^ r)) = 0 := by
    rw [Finset.smul_sum, ← hop']
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : m + 1 - 1 - r = m - r := by omega
    have hsub2 : m - (m - r) = r := by omega
    rw [hsub, hsub2, hsym r hrm, smul_smul]
    congr 1
    have hpow : (-1 : k) ^ m * (-1 : k) ^ r = (-1 : k) ^ (m - r) := by
      have hm_eq : m = (m - r) + r := (Nat.sub_add_cancel hrm).symm
      calc (-1 : k) ^ m * (-1 : k) ^ r
          = (-1 : k) ^ (m - r) * ((-1 : k) ^ r * (-1 : k) ^ r) := by
            conv_lhs => rw [hm_eq, pow_add]
            ring
        _ = (-1 : k) ^ (m - r) * (((-1 : k) * (-1 : k)) ^ r) := by rw [mul_pow]
        _ = (-1 : k) ^ (m - r) := by simp
    calc (-1 : k) ^ m * ((-1 : k) ^ r * qBinom v m r)
        = ((-1 : k) ^ m * (-1 : k) ^ r) * qBinom v m r := by ring
      _ = (-1 : k) ^ (m - r) * qBinom v m r := by rw [hpow]
  have hne : (-1 : k) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  exact (smul_eq_zero.mp hfactor).resolve_left hne

private lemma map_op_mul (M₁ M₂ : Submodule k R) :
    Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap (M₁ * M₂) =
      Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap M₂ *
        Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap M₁ := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      change MulOpposite.op (a * b) ∈ _
      rw [MulOpposite.op_mul]
      exact Submodule.mul_mem_mul ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · refine Submodule.mul_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    refine ⟨a * b, Submodule.mul_mem_mul ha hb, ?_⟩
    exact (MulOpposite.op_mul a b).symm

private lemma map_op_subAlg (x : R) :
    Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap (subAlg (k := k) x) =
      subAlg (k := k) (MulOpposite.op x) := by
  rw [subAlg_eq_span_pow, subAlg_eq_span_pow, Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (MulOpposite.op_pow x n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨x ^ n, ⟨n, rfl⟩, (MulOpposite.op_pow x n).symm⟩

private lemma map_op_adjoin_pair (x y : R) :
    Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap
        (Algebra.adjoin k ({x, y} : Set R)).toSubmodule =
      (Algebra.adjoin k ({MulOpposite.op x, MulOpposite.op y} : Set Rᵐᵒᵖ)).toSubmodule := by
  set Aop : Subalgebra k Rᵐᵒᵖ := Algebra.adjoin k ({MulOpposite.op x, MulOpposite.op y} : Set Rᵐᵒᵖ)
  set A : Subalgebra k R := Algebra.adjoin k ({x, y} : Set R)
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    let S : Subalgebra k R :=
      { carrier := {r : R | MulOpposite.op r ∈ Aop}
        mul_mem' := fun {u v} hu hv => by
          show MulOpposite.op (u * v) ∈ Aop
          rw [MulOpposite.op_mul]
          exact Aop.mul_mem hv hu
        one_mem' := by
          show MulOpposite.op (1 : R) ∈ Aop
          rw [MulOpposite.op_one]; exact Aop.one_mem
        add_mem' := fun {u v} hu hv => by
          show MulOpposite.op (u + v) ∈ Aop
          rw [MulOpposite.op_add]; exact Aop.add_mem hu hv
        zero_mem' := by
          show MulOpposite.op (0 : R) ∈ Aop
          rw [MulOpposite.op_zero]; exact Aop.zero_mem
        algebraMap_mem' := fun c => by
          show MulOpposite.op (algebraMap k R c) ∈ Aop
          rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one,
            ← Algebra.algebraMap_eq_smul_one]
          exact Aop.algebraMap_mem c }
    have hsub : A ≤ S := by
      refine Algebra.adjoin_le ?_
      rintro z (rfl | rfl)
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    exact hsub ha
  · intro z hz
    let T : Subalgebra k Rᵐᵒᵖ :=
      { carrier := {w : Rᵐᵒᵖ | MulOpposite.unop w ∈ A}
        mul_mem' := fun {u v} hu hv => by
          show MulOpposite.unop (u * v) ∈ A
          rw [MulOpposite.unop_mul]; exact A.mul_mem hv hu
        one_mem' := by
          show MulOpposite.unop (1 : Rᵐᵒᵖ) ∈ A
          rw [MulOpposite.unop_one]; exact A.one_mem
        add_mem' := fun {u v} hu hv => by
          show MulOpposite.unop (u + v) ∈ A
          rw [MulOpposite.unop_add]; exact A.add_mem hu hv
        zero_mem' := by
          show MulOpposite.unop (0 : Rᵐᵒᵖ) ∈ A
          rw [MulOpposite.unop_zero]; exact A.zero_mem
        algebraMap_mem' := fun c => by
          show MulOpposite.unop (algebraMap k Rᵐᵒᵖ c) ∈ A
          rw [Algebra.algebraMap_eq_smul_one, MulOpposite.unop_smul, MulOpposite.unop_one,
            ← Algebra.algebraMap_eq_smul_one]
          exact A.algebraMap_mem c }
    have hsub : Aop ≤ T := by
      refine Algebra.adjoin_le ?_
      rintro w (rfl | rfl)
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    exact ⟨MulOpposite.unop z, hsub hz, MulOpposite.op_unop z⟩

private lemma rank2_B2_rev {vx vy : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    (hvy0 : vy ≠ 0) (hvyn : ∀ n : ℕ, 0 < n → vy ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (hsy : ∑ r ∈ Finset.range 4, ((-1 : k) ^ r * qBinom vy 3 r) • (y ^ (3 - r) * x * y ^ r) = 0) :
    subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x =
      (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
  have hop := rank2_B2 (R := Rᵐᵒᵖ) hvx0 hvxn hvy0 hvyn
    (serre_mulOpposite qBinom_symm_2 hsx) (serre_mulOpposite (qBinom_symm_3 hvy0) hsy)
  have hmap : Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap
        (subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x) =
      Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap
        (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
    simp only [map_op_mul, map_op_subAlg, map_op_adjoin_pair, ← mul_assoc]
    exact hop
  exact Submodule.map_injective_of_injective (MulOpposite.opLinearEquiv k).injective hmap

private lemma rank2_G2_rev {vx vy : k} (hvx0 : vx ≠ 0) (hvxn : ∀ n : ℕ, 0 < n → vx ^ n ≠ 1)
    (hvy0 : vy ≠ 0) (hvyn : ∀ n : ℕ, 0 < n → vy ^ n ≠ 1)
    {x y : R}
    (hsx : ∑ r ∈ Finset.range 3, ((-1 : k) ^ r * qBinom vx 2 r) • (x ^ (2 - r) * y * x ^ r) = 0)
    (hsy : ∑ r ∈ Finset.range 5, ((-1 : k) ^ r * qBinom vy 4 r) • (y ^ (4 - r) * x * y ^ r) = 0) :
    subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y *
      subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x =
      (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
  have hop := rank2_G2 (R := Rᵐᵒᵖ) hvx0 hvxn hvy0 hvyn
    (serre_mulOpposite qBinom_symm_2 hsx) (serre_mulOpposite (qBinom_symm_4 hvy0) hsy)
  have hmap : Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap
        (subAlg (k := k) y * subAlg (k := k) x * subAlg (k := k) y *
          subAlg (k := k) x * subAlg (k := k) y * subAlg (k := k) x) =
      Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap
        (Algebra.adjoin k ({x, y} : Set R)).toSubmodule := by
    simp only [map_op_mul, map_op_subAlg, map_op_adjoin_pair, ← mul_assoc]
    exact hop
  exact Submodule.map_injective_of_injective (MulOpposite.opLinearEquiv k).injective hmap

/-! #### q-commutation and factorization of `U^+_q(sl_2)_i` -/

private lemma smul_comm_pow_right {a b : R} {c : k} (h : a * b = c • (b * a)) (n : ℕ) :
    a * b ^ n = c ^ n • (b ^ n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, h, Algebra.smul_mul_assoc, mul_assoc, ih,
      Algebra.mul_smul_comm, smul_smul, ← pow_succ', mul_assoc]

private lemma smul_comm_pow_pow {a b : R} {c : k} (h : a * b = c • (b * a)) (m n : ℕ) :
    a ^ m * b ^ n = (c ^ n) ^ m • (b ^ n * a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, ← mul_assoc, smul_comm_pow_right h n,
      Algebra.smul_mul_assoc, smul_smul, ← pow_succ, mul_assoc]

private lemma smul_comm_subAlg_le {a b : R} {c : k} (h : a * b = c • (b * a)) :
    subAlg (k := k) a * subAlg (k := k) b ≤ subAlg (k := k) b * subAlg (k := k) a := by
  refine Submodule.mul_le.mpr fun u hu v hv => ?_
  rw [subAlg_eq_span_pow] at hu hv
  refine Submodule.span_induction ?_ (by simp)
    (fun s t _ _ hs ht => by rw [add_mul]; exact Submodule.add_mem _ hs ht)
    (fun r s _ hs => by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r hs) hu
  rintro _ ⟨m, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun s t _ _ hs ht => by rw [mul_add]; exact Submodule.add_mem _ hs ht)
    (fun r s _ hs => by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r hs) hv
  rintro _ ⟨n, rfl⟩
  rw [smul_comm_pow_pow h m n]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (pow_mem_subAlg b n) (pow_mem_subAlg a m))

private lemma smul_comm_subAlg_eq {a b : R} {c : k} (hc : c ≠ 0) (h : a * b = c • (b * a)) :
    subAlg (k := k) a * subAlg (k := k) b = subAlg (k := k) b * subAlg (k := k) a := by
  have hrev : b * a = c⁻¹ • (a * b) := by rw [h, inv_smul_smul₀ hc]
  exact le_antisymm (smul_comm_subAlg_le h) (smul_comm_subAlg_le hrev)

private lemma subalgebra_mul_self (A : Subalgebra k R) :
    A.toSubmodule * A.toSubmodule = A.toSubmodule := by
  apply le_antisymm
  · exact Submodule.mul_le.mpr fun _ ha _ hb => A.mul_mem ha hb
  · intro x hx
    have h1 : (1 : R) ∈ A.toSubmodule := A.one_mem
    simpa using Submodule.mul_mem_mul hx h1

private lemma subalgebra_sup_eq_mul {A B : Subalgebra k R}
    (hcomm : B.toSubmodule * A.toSubmodule ≤ A.toSubmodule * B.toSubmodule) :
    (A ⊔ B).toSubmodule = A.toSubmodule * B.toSubmodule := by
  have hA1 : (1 : R) ∈ A.toSubmodule := A.one_mem
  have hB1 : (1 : R) ∈ B.toSubmodule := B.one_mem
  apply le_antisymm
  · let S : Subalgebra k R :=
      { A.toSubmodule * B.toSubmodule with
        one_mem' := by simpa using Submodule.mul_mem_mul hA1 hB1
        mul_mem' := fun {x y} hx hy => by
          have hxy : x * y ∈ (A.toSubmodule * B.toSubmodule) * (A.toSubmodule * B.toSubmodule) :=
            Submodule.mul_mem_mul hx hy
          have hle1 : A.toSubmodule * (B.toSubmodule * A.toSubmodule) ≤
              A.toSubmodule * (A.toSubmodule * B.toSubmodule) :=
            Submodule.mul_le.mpr fun _ ha _ hba => Submodule.mul_mem_mul ha (hcomm hba)
          have hle2 : A.toSubmodule * (B.toSubmodule * A.toSubmodule) * B.toSubmodule ≤
              A.toSubmodule * (A.toSubmodule * B.toSubmodule) * B.toSubmodule :=
            Submodule.mul_le.mpr fun _ h1 _ hb => Submodule.mul_mem_mul (hle1 h1) hb
          have hle : (A.toSubmodule * B.toSubmodule) * (A.toSubmodule * B.toSubmodule) ≤
              A.toSubmodule * B.toSubmodule := by
            calc (A.toSubmodule * B.toSubmodule) * (A.toSubmodule * B.toSubmodule)
                = A.toSubmodule * (B.toSubmodule * A.toSubmodule) * B.toSubmodule := by
                  simp only [mul_assoc]
              _ ≤ A.toSubmodule * (A.toSubmodule * B.toSubmodule) * B.toSubmodule := hle2
              _ = (A.toSubmodule * A.toSubmodule) * (B.toSubmodule * B.toSubmodule) := by
                  simp only [mul_assoc]
              _ = A.toSubmodule * B.toSubmodule := by
                  rw [subalgebra_mul_self A, subalgebra_mul_self B]
          exact hle hxy
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (by simpa using Submodule.mul_mem_mul hA1 hB1) }
    have hA : A ≤ S := fun x hx => by
      show x ∈ A.toSubmodule * B.toSubmodule
      have hx' : x ∈ A.toSubmodule := hx
      simpa using Submodule.mul_mem_mul hx' hB1
    have hB : B ≤ S := fun y hy => by
      show y ∈ A.toSubmodule * B.toSubmodule
      have hy' : y ∈ B.toSubmodule := hy
      simpa using Submodule.mul_mem_mul hA1 hy'
    exact sup_le hA hB
  · refine Submodule.mul_le.mpr fun _ ha _ hb =>
      (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) ha) ((le_sup_right : B ≤ A ⊔ B) hb)

end Rank2

/-! ### Part 2C: `U_q(g)` relations and rank-2 braid invariance -/

section UqBraid

variable {I k : Type*} [Field k]

private lemma uqMk_rel {q : k} {A : Matrix I I ℤ} {d : I → ℕ}
    {x y : FreeAlgebra k (UqGen I)} (h : UqRel q A d x y) :
    uqMk q A d x = uqMk q A d y :=
  RingQuot.mkAlgHom_rel k h

private lemma genK_mul_genKinv (q : k) (A : Matrix I I ℤ) (d : I → ℕ) (i : I) :
    genK q A d i * genKinv q A d i = 1 := by
  simpa [genK, genKinv, map_mul, map_one] using
    uqMk_rel (UqRel.kMulKinv (q := q) (A := A) (d := d) i)

private lemma genKinv_mul_genK (q : k) (A : Matrix I I ℤ) (d : I → ℕ) (i : I) :
    genKinv q A d i * genK q A d i = 1 := by
  simpa [genK, genKinv, map_mul, map_one] using
    uqMk_rel (UqRel.kinvMulK (q := q) (A := A) (d := d) i)

private lemma genK_mul_genK (q : k) (A : Matrix I I ℤ) (d : I → ℕ) (i j : I) :
    genK q A d i * genK q A d j = genK q A d j * genK q A d i := by
  simpa [genK, map_mul] using uqMk_rel (UqRel.kComm (q := q) (A := A) (d := d) i j)

private lemma genK_mul_genE (q : k) (A : Matrix I I ℤ) (d : I → ℕ) (i j : I) :
    genK q A d i * genE q A d j =
      (q ^ ((d i : ℤ) * A i j)) • (genE q A d j * genK q A d i) := by
  simpa [genK, genE, map_mul, map_smul] using uqMk_rel (UqRel.kConjE (q := q) (A := A) (d := d) i j)

private lemma genKinv_mul_genE {q : k} (hq0 : q ≠ 0) (A : Matrix I I ℤ) (d : I → ℕ) (i j : I) :
    genKinv q A d i * genE q A d j =
      (q ^ ((d i : ℤ) * A i j))⁻¹ • (genE q A d j * genKinv q A d i) := by
  have h1 := congrArg (fun z => genKinv q A d i * z * genKinv q A d i) (genK_mul_genE q A d i j)
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h1
  have hL : genKinv q A d i * (genK q A d i * genE q A d j) * genKinv q A d i =
      genE q A d j * genKinv q A d i := by
    rw [← mul_assoc (genKinv q A d i), genKinv_mul_genK, one_mul]
  have hR : genKinv q A d i * (genE q A d j * genK q A d i) * genKinv q A d i =
      genKinv q A d i * genE q A d j := by
    rw [mul_assoc (genKinv q A d i), mul_assoc, genK_mul_genKinv, mul_one]
  rw [hL, hR] at h1
  have hc : q ^ ((d i : ℤ) * A i j) ≠ 0 := zpow_ne_zero _ hq0
  rw [h1, inv_smul_smul₀ hc]

private lemma genKinv_mul_genK_comm (q : k) (A : Matrix I I ℤ) (d : I → ℕ) (i j : I) :
    genKinv q A d i * genK q A d j = genK q A d j * genKinv q A d i := by
  have h1 := congrArg (fun z => genKinv q A d i * z * genKinv q A d i) (genK_mul_genK q A d j i)
  have hL : genKinv q A d i * (genK q A d j * genK q A d i) * genKinv q A d i =
      genKinv q A d i * genK q A d j := by
    rw [mul_assoc (genKinv q A d i), mul_assoc, genK_mul_genKinv, mul_one]
  have hR : genKinv q A d i * (genK q A d i * genK q A d j) * genKinv q A d i =
      genK q A d j * genKinv q A d i := by
    rw [← mul_assoc (genKinv q A d i), genKinv_mul_genK, one_mul]
  rw [hL, hR] at h1
  exact h1

private lemma genKinv_mul_genKinv (q : k) (A : Matrix I I ℤ) (d : I → ℕ) (i j : I) :
    genKinv q A d i * genKinv q A d j = genKinv q A d j * genKinv q A d i := by
  have h1 := congrArg (fun z => genKinv q A d j * z * genKinv q A d j)
    (genKinv_mul_genK_comm q A d i j)
  have hL : genKinv q A d j * (genKinv q A d i * genK q A d j) * genKinv q A d j =
      genKinv q A d j * genKinv q A d i := by
    rw [mul_assoc (genKinv q A d j), mul_assoc, genK_mul_genKinv, mul_one]
  have hR : genKinv q A d j * (genK q A d j * genKinv q A d i) * genKinv q A d j =
      genKinv q A d i * genKinv q A d j := by
    rw [← mul_assoc (genKinv q A d j), genKinv_mul_genK, one_mul]
  rw [hL, hR] at h1
  exact h1.symm

private lemma genE_serre (q : k) (A : Matrix I I ℤ) (d : I → ℕ) {i j : I} (h : i ≠ j)
    (hA : A i j ≤ 0) :
    ∑ r ∈ Finset.range ((1 - A i j).toNat + 1),
      ((-1 : k) ^ r * qBinom (q ^ d i) (1 - A i j).toNat r) •
        (genE q A d i ^ ((1 - A i j).toNat - r) * genE q A d j * genE q A d i ^ r) = 0 := by
  have hrel := uqMk_rel (UqRel.serreE (q := q) (A := A) (d := d) i j h hA)
  simpa only [map_sum, map_smul, map_mul, map_pow, map_zero, genE] using hrel

private lemma genE_comm_of_zero {q : k} {A : Matrix I I ℤ} {d : I → ℕ} {i j : I}
    (h : i ≠ j) (h0 : A i j = 0) :
    genE q A d i * genE q A d j = genE q A d j * genE q A d i := by
  have hs := genE_serre q A d h (by omega)
  have ht : (1 - A i j).toNat = 1 := by rw [h0]; rfl
  rw [ht] at hs
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    qBinom, pow_zero, pow_one, one_mul, mul_one, mul_zero, Nat.sub_zero,
    Nat.sub_self, one_smul] at hs
  have hsub : genE q A d i * genE q A d j - genE q A d j * genE q A d i = 0 := by
    rw [← hs]
    module
  exact sub_eq_zero.mp hsub

private lemma wordSubmoduleProd_append {R : Type*} [Ring R] [Algebra k R]
    (S : I → Subalgebra k R) (u v : List I) :
    wordSubmoduleProd S (u ++ v) = wordSubmoduleProd S u * wordSubmoduleProd S v := by
  simp only [wordSubmoduleProd, List.map_append, List.prod_append]

private lemma braid_eq_of_factor {R : Type*} [Ring R] [Algebra k R]
    (S K_alg : I → Subalgebra k R) (E : I → R)
    (hS : ∀ i, (S i).toSubmodule = subAlg (k := k) (E i) * (K_alg i).toSubmodule)
    (hKE : ∀ i j, (K_alg i).toSubmodule * subAlg (k := k) (E j) =
      subAlg (k := k) (E j) * (K_alg i).toSubmodule)
    (hKK : ∀ i j, (K_alg i).toSubmodule * (K_alg j).toSubmodule =
      (K_alg j).toSubmodule * (K_alg i).toSubmodule) :
    (∀ i j,
      wordSubmoduleProd S [j, i] =
        (subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg j).toSubmodule * (K_alg i).toSubmodule)) ∧
    (∀ i j,
      wordSubmoduleProd S [i, j, i] =
        (subAlg (k := k) (E i) * subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg i).toSubmodule * (K_alg j).toSubmodule)) ∧
    (∀ i j,
      wordSubmoduleProd S [j, i, j, i] =
        (subAlg (k := k) (E j) * subAlg (k := k) (E i) *
          subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg j).toSubmodule * (K_alg i).toSubmodule)) ∧
    (∀ i j,
      wordSubmoduleProd S [j, i, j, i, j, i] =
        (subAlg (k := k) (E j) * subAlg (k := k) (E i) * subAlg (k := k) (E j) *
          subAlg (k := k) (E i) * subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg j).toSubmodule * (K_alg i).toSubmodule)) := by
  have h2 : ∀ i j,
      wordSubmoduleProd S [j, i] =
        (subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
    intro i j
    simp only [wordSubmoduleProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hS]
    calc subAlg (E j) * (K_alg j).toSubmodule * (subAlg (E i) * (K_alg i).toSubmodule)
        = subAlg (E j) * ((K_alg j).toSubmodule * subAlg (E i)) * (K_alg i).toSubmodule := by
          simp only [mul_assoc]
      _ = subAlg (E j) * (subAlg (E i) * (K_alg j).toSubmodule) * (K_alg i).toSubmodule := by
          rw [hKE j i]
      _ = (subAlg (E j) * subAlg (E i)) * ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
          simp only [mul_assoc]
  have hK3 : ∀ i j,
      (K_alg i).toSubmodule * (K_alg j).toSubmodule * (K_alg i).toSubmodule =
        (K_alg i).toSubmodule * (K_alg j).toSubmodule := by
    intro i j
    calc (K_alg i).toSubmodule * (K_alg j).toSubmodule * (K_alg i).toSubmodule
        = (K_alg i).toSubmodule * ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := mul_assoc _ _ _
      _ = (K_alg i).toSubmodule * ((K_alg i).toSubmodule * (K_alg j).toSubmodule) := by rw [hKK j i]
      _ = ((K_alg i).toSubmodule * (K_alg i).toSubmodule) * (K_alg j).toSubmodule :=
          (mul_assoc _ _ _).symm
      _ = (K_alg i).toSubmodule * (K_alg j).toSubmodule := by rw [subalgebra_mul_self]
  have hK22 : ∀ i j,
      ((K_alg j).toSubmodule * (K_alg i).toSubmodule) *
        ((K_alg j).toSubmodule * (K_alg i).toSubmodule) =
        (K_alg j).toSubmodule * (K_alg i).toSubmodule := by
    intro i j
    calc ((K_alg j).toSubmodule * (K_alg i).toSubmodule) *
          ((K_alg j).toSubmodule * (K_alg i).toSubmodule)
        = ((K_alg j).toSubmodule * (K_alg i).toSubmodule * (K_alg j).toSubmodule) *
            (K_alg i).toSubmodule := by simp only [mul_assoc]
      _ = ((K_alg j).toSubmodule * (K_alg i).toSubmodule) * (K_alg i).toSubmodule := by rw [hK3 j i]
      _ = (K_alg j).toSubmodule * ((K_alg i).toSubmodule * (K_alg i).toSubmodule) := mul_assoc _ _ _
      _ = (K_alg j).toSubmodule * (K_alg i).toSubmodule := by rw [subalgebra_mul_self]
  have hKpairE : ∀ a b c,
      ((K_alg a).toSubmodule * (K_alg b).toSubmodule) * subAlg (k := k) (E c) =
        subAlg (k := k) (E c) * ((K_alg a).toSubmodule * (K_alg b).toSubmodule) := by
    intro a b c
    calc ((K_alg a).toSubmodule * (K_alg b).toSubmodule) * subAlg (E c)
        = (K_alg a).toSubmodule * ((K_alg b).toSubmodule * subAlg (E c)) := mul_assoc _ _ _
      _ = (K_alg a).toSubmodule * (subAlg (E c) * (K_alg b).toSubmodule) := by rw [hKE b c]
      _ = ((K_alg a).toSubmodule * subAlg (E c)) * (K_alg b).toSubmodule := (mul_assoc _ _ _).symm
      _ = (subAlg (E c) * (K_alg a).toSubmodule) * (K_alg b).toSubmodule := by rw [hKE a c]
      _ = subAlg (E c) * ((K_alg a).toSubmodule * (K_alg b).toSubmodule) := mul_assoc _ _ _
  have h3 : ∀ i j,
      wordSubmoduleProd S [i, j, i] =
        (subAlg (k := k) (E i) * subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg i).toSubmodule * (K_alg j).toSubmodule) := by
    intro i j
    have hsplit : ([i, j, i] : List I) = [i, j] ++ [i] := rfl
    rw [hsplit, wordSubmoduleProd_append, h2 j i]
    simp only [wordSubmoduleProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hS]
    calc (subAlg (E i) * subAlg (E j)) * ((K_alg i).toSubmodule * (K_alg j).toSubmodule) *
          (subAlg (E i) * (K_alg i).toSubmodule)
        = (subAlg (E i) * subAlg (E j)) *
            (((K_alg i).toSubmodule * (K_alg j).toSubmodule) * subAlg (E i)) *
            (K_alg i).toSubmodule := by simp only [mul_assoc]
      _ = (subAlg (E i) * subAlg (E j)) *
            (subAlg (E i) * ((K_alg i).toSubmodule * (K_alg j).toSubmodule)) *
            (K_alg i).toSubmodule := by rw [hKpairE i j i]
      _ = (subAlg (E i) * subAlg (E j) * subAlg (E i)) *
            ((K_alg i).toSubmodule * (K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
          simp only [mul_assoc]
      _ = (subAlg (E i) * subAlg (E j) * subAlg (E i)) *
            ((K_alg i).toSubmodule * (K_alg j).toSubmodule) := by rw [hK3 i j]
  have h4 : ∀ i j,
      wordSubmoduleProd S [j, i, j, i] =
        (subAlg (k := k) (E j) * subAlg (k := k) (E i) *
          subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
    intro i j
    have hsplit : ([j, i, j, i] : List I) = [j, i] ++ [j, i] := rfl
    rw [hsplit, wordSubmoduleProd_append, h2 i j]
    calc (subAlg (E j) * subAlg (E i)) * ((K_alg j).toSubmodule * (K_alg i).toSubmodule) *
          ((subAlg (E j) * subAlg (E i)) * ((K_alg j).toSubmodule * (K_alg i).toSubmodule))
        = (subAlg (E j) * subAlg (E i)) *
            (((K_alg j).toSubmodule * (K_alg i).toSubmodule) * subAlg (E j)) *
            subAlg (E i) * ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
          simp only [mul_assoc]
      _ = (subAlg (E j) * subAlg (E i) * subAlg (E j)) *
            (((K_alg j).toSubmodule * (K_alg i).toSubmodule) * subAlg (E i)) *
            ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
          rw [hKpairE j i j]; simp only [mul_assoc]
      _ = (subAlg (E j) * subAlg (E i) * subAlg (E j) * subAlg (E i)) *
            (((K_alg j).toSubmodule * (K_alg i).toSubmodule) *
              ((K_alg j).toSubmodule * (K_alg i).toSubmodule)) := by
          rw [hKpairE j i i]; simp only [mul_assoc]
      _ = (subAlg (E j) * subAlg (E i) * subAlg (E j) * subAlg (E i)) *
            ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by rw [hK22 i j]
  have h6 : ∀ i j,
      wordSubmoduleProd S [j, i, j, i, j, i] =
        (subAlg (k := k) (E j) * subAlg (k := k) (E i) * subAlg (k := k) (E j) *
          subAlg (k := k) (E i) * subAlg (k := k) (E j) * subAlg (k := k) (E i)) *
          ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
    intro i j
    have hsplit : ([j, i, j, i, j, i] : List I) = [j, i, j, i] ++ [j, i] := rfl
    rw [hsplit, wordSubmoduleProd_append, h4 i j, h2 i j]
    calc (subAlg (E j) * subAlg (E i) * subAlg (E j) * subAlg (E i)) *
            ((K_alg j).toSubmodule * (K_alg i).toSubmodule) *
          ((subAlg (E j) * subAlg (E i)) * ((K_alg j).toSubmodule * (K_alg i).toSubmodule))
        = (subAlg (E j) * subAlg (E i) * subAlg (E j) * subAlg (E i)) *
            (((K_alg j).toSubmodule * (K_alg i).toSubmodule) * subAlg (E j)) *
            subAlg (E i) * ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
          simp only [mul_assoc]
      _ = (subAlg (E j) * subAlg (E i) * subAlg (E j) * subAlg (E i) * subAlg (E j)) *
            (((K_alg j).toSubmodule * (K_alg i).toSubmodule) * subAlg (E i)) *
            ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
          rw [hKpairE j i j]; simp only [mul_assoc]
      _ = (subAlg (E j) * subAlg (E i) * subAlg (E j) * subAlg (E i) *
            subAlg (E j) * subAlg (E i)) *
            (((K_alg j).toSubmodule * (K_alg i).toSubmodule) *
              ((K_alg j).toSubmodule * (K_alg i).toSubmodule)) := by
          rw [hKpairE j i i]; simp only [mul_assoc]
      _ = (subAlg (E j) * subAlg (E i) * subAlg (E j) * subAlg (E i) *
            subAlg (E j) * subAlg (E i)) *
            ((K_alg j).toSubmodule * (K_alg i).toSubmodule) := by rw [hK22 i j]
  exact ⟨h2, h3, h4, h6⟩

private lemma uPlusSl2_factor {q : k} (hq0 : q ≠ 0) (A : Matrix I I ℤ) (d : I → ℕ) :
    let K_alg : I → Subalgebra k (Uq k q A d) := fun i => Algebra.adjoin k {genK q A d i}
    (∀ i, (uPlusSl2 k q A d i).toSubmodule =
      subAlg (k := k) (genE q A d i) * (K_alg i).toSubmodule) ∧
    (∀ i j, (K_alg i).toSubmodule * subAlg (k := k) (genE q A d j) =
      subAlg (k := k) (genE q A d j) * (K_alg i).toSubmodule) ∧
    (∀ i j, (K_alg i).toSubmodule * (K_alg j).toSubmodule =
      (K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
  intro K_alg
  have hKE : ∀ i j, (K_alg i).toSubmodule * subAlg (k := k) (genE q A d j) =
      subAlg (k := k) (genE q A d j) * (K_alg i).toSubmodule := fun i j =>
    smul_comm_subAlg_eq (zpow_ne_zero _ hq0) (genK_mul_genE q A d i j)
  have hKK : ∀ i j, (K_alg i).toSubmodule * (K_alg j).toSubmodule =
      (K_alg j).toSubmodule * (K_alg i).toSubmodule := fun i j =>
    smul_comm_subAlg_eq one_ne_zero (by simpa using genK_mul_genK q A d i j)
  refine ⟨fun i => ?_, hKE, hKK⟩
  have hsup : uPlusSl2 k q A d i = Algebra.adjoin k {genE q A d i} ⊔ K_alg i := by
    rw [uPlusSl2, ← Algebra.adjoin_union, Set.singleton_union]
  rw [hsup, subalgebra_sup_eq_mul (hKE i i).le]
  rfl

private lemma uPlusSl2Inv_factor {q : k} (hq0 : q ≠ 0) (A : Matrix I I ℤ) (d : I → ℕ) :
    let K_alg : I → Subalgebra k (Uq k q A d) :=
      fun i => Algebra.adjoin k {genK q A d i, genKinv q A d i}
    (∀ i, (uPlusSl2Inv k q A d i).toSubmodule =
      subAlg (k := k) (genE q A d i) * (K_alg i).toSubmodule) ∧
    (∀ i j, (K_alg i).toSubmodule * subAlg (k := k) (genE q A d j) =
      subAlg (k := k) (genE q A d j) * (K_alg i).toSubmodule) ∧
    (∀ i j, (K_alg i).toSubmodule * (K_alg j).toSubmodule =
      (K_alg j).toSubmodule * (K_alg i).toSubmodule) := by
  intro K_alg
  have hKeq : ∀ i, (K_alg i).toSubmodule =
      subAlg (k := k) (genK q A d i) * subAlg (k := k) (genKinv q A d i) := fun i =>
    (rank2_comm (by rw [genK_mul_genKinv, genKinv_mul_genK])).symm
  have hK_E : ∀ i j, subAlg (k := k) (genK q A d i) * subAlg (k := k) (genE q A d j) =
      subAlg (k := k) (genE q A d j) * subAlg (k := k) (genK q A d i) := fun i j =>
    smul_comm_subAlg_eq (zpow_ne_zero _ hq0) (genK_mul_genE q A d i j)
  have hKi_E : ∀ i j, subAlg (k := k) (genKinv q A d i) * subAlg (k := k) (genE q A d j) =
      subAlg (k := k) (genE q A d j) * subAlg (k := k) (genKinv q A d i) := fun i j =>
    smul_comm_subAlg_eq (inv_ne_zero (zpow_ne_zero _ hq0)) (genKinv_mul_genE hq0 A d i j)
  have hKE : ∀ i j, (K_alg i).toSubmodule * subAlg (k := k) (genE q A d j) =
      subAlg (k := k) (genE q A d j) * (K_alg i).toSubmodule := by
    intro i j
    rw [hKeq i, mul_assoc, hKi_E i j, ← mul_assoc, hK_E i j, mul_assoc]
  have hK_K : ∀ i j, subAlg (k := k) (genK q A d i) * subAlg (k := k) (genK q A d j) =
      subAlg (k := k) (genK q A d j) * subAlg (k := k) (genK q A d i) := fun i j =>
    smul_comm_subAlg_eq one_ne_zero (by simpa using genK_mul_genK q A d i j)
  have hKi_K : ∀ i j, subAlg (k := k) (genKinv q A d i) * subAlg (k := k) (genK q A d j) =
      subAlg (k := k) (genK q A d j) * subAlg (k := k) (genKinv q A d i) := fun i j =>
    smul_comm_subAlg_eq one_ne_zero (by simpa using genKinv_mul_genK_comm q A d i j)
  have hKi_Ki : ∀ i j, subAlg (k := k) (genKinv q A d i) * subAlg (k := k) (genKinv q A d j) =
      subAlg (k := k) (genKinv q A d j) * subAlg (k := k) (genKinv q A d i) := fun i j =>
    smul_comm_subAlg_eq one_ne_zero (by simpa using genKinv_mul_genKinv q A d i j)
  have hKK : ∀ i j, (K_alg i).toSubmodule * (K_alg j).toSubmodule =
      (K_alg j).toSubmodule * (K_alg i).toSubmodule := by
    intro i j
    rw [hKeq i, hKeq j]
    calc subAlg (genK q A d i) * subAlg (genKinv q A d i) *
          (subAlg (genK q A d j) * subAlg (genKinv q A d j))
        = subAlg (genK q A d i) * (subAlg (genKinv q A d i) * subAlg (genK q A d j)) *
            subAlg (genKinv q A d j) := by simp only [mul_assoc]
      _ = (subAlg (genK q A d i) * subAlg (genK q A d j)) *
            (subAlg (genKinv q A d i) * subAlg (genKinv q A d j)) := by
          rw [hKi_K i j]; simp only [mul_assoc]
      _ = (subAlg (genK q A d j) * subAlg (genK q A d i)) *
            (subAlg (genKinv q A d j) * subAlg (genKinv q A d i)) := by
          rw [hK_K i j, hKi_Ki i j]
      _ = subAlg (genK q A d j) * (subAlg (genK q A d i) * subAlg (genKinv q A d j)) *
            subAlg (genKinv q A d i) := by simp only [mul_assoc]
      _ = subAlg (genK q A d j) * subAlg (genKinv q A d j) *
            (subAlg (genK q A d i) * subAlg (genKinv q A d i)) := by
          rw [← hKi_K j i]; simp only [mul_assoc]
  refine ⟨fun i => ?_, hKE, hKK⟩
  have hsup : uPlusSl2Inv k q A d i = Algebra.adjoin k {genE q A d i} ⊔ K_alg i := by
    rw [uPlusSl2Inv, ← Algebra.adjoin_union, Set.singleton_union]
  rw [hsup, subalgebra_sup_eq_mul (hKE i i).le]
  rfl

end UqBraid

/-! ### Part 3: Matsumoto's theorem for `RootPairing.weylGroup` -/

section Matsumoto

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  (P : RootPairing ι ℚ M N) (b : P.Base)

private noncomputable def sRefl (i : b.support) : P.weylGroup :=
  RootPairing.weylGroup.ofIdx P i.1

private lemma sRefl_mul_self (i : b.support) : sRefl P b i * sRefl P b i = 1 := by
  apply Subtype.ext
  change RootPairing.Equiv.reflection P i.1 * RootPairing.Equiv.reflection P i.1 = 1
  rw [mul_eq_one_iff_eq_inv, RootPairing.Equiv.reflection_inv]

private lemma weylWordProd_nil : weylWordProd P b [] = 1 := rfl

private lemma weylWordProd_cons (i : b.support) (ω : List b.support) :
    weylWordProd P b (i :: ω) = sRefl P b i * weylWordProd P b ω := rfl

private lemma weylWordProd_append (u v : List b.support) :
    weylWordProd P b (u ++ v) = weylWordProd P b u * weylWordProd P b v := by
  simp only [weylWordProd, List.map_append, List.prod_append]

private lemma weylWordProd_singleton (i : b.support) :
    weylWordProd P b [i] = sRefl P b i := by
  simp [weylWordProd, sRefl]

private noncomputable def wAct (w : P.weylGroup) (r : ι) : ι :=
  P.weylGroupToPerm w r

private lemma wAct_one (r : ι) : wAct P 1 r = r := by
  simp [wAct]

private lemma wAct_mul (w₁ w₂ : P.weylGroup) (r : ι) :
    wAct P (w₁ * w₂) r = wAct P w₁ (wAct P w₂ r) := by
  simp [wAct]

private lemma wAct_sRefl (i : b.support) (r : ι) :
    wAct P (sRefl P b i) r = P.reflectionPerm i.1 r := by
  rfl

private lemma root_wAct (w : P.weylGroup) (r : ι) :
    P.root (wAct P w r) = w • P.root r :=
  (P.weylGroup_apply_root w r).symm

private lemma weylGroup_smul_comm (w : P.weylGroup) (c : ℚ) (x : M) :
    w • (c • x) = c • (w • x) :=
  smul_comm w.1 c x

private lemma wAct_neg (w : P.weylGroup) (r : ι) :
    letI := P.indexNeg
    wAct P w (-r) = -(wAct P w r) := by
  let := P.indexNeg
  apply P.root.injective
  rw [root_wAct]
  simp [← root_wAct]

private lemma coroot'_wAct (u : P.weylGroup) (j : ι) (m : M) :
    P.coroot' (wAct P u j) (u • m) = P.coroot' j m := by
  change (P.flip.toPerfPair (P.coroot (u.1.toHom.indexEquiv j))) (u.1.toHom.weightMap m) =
    (P.flip.toPerfPair (P.coroot j)) m
  have h1 := RootPairing.Hom.weight_coweight_transpose_apply P P
    (P.coroot (u.1.toHom.indexEquiv j)) u.1.toHom
  have h2 := congrArg (fun f => f m) h1
  simp only [LinearMap.dualMap_apply] at h2
  rw [h2, RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]

private lemma conj_sRefl (u : P.weylGroup) (a j : b.support) (h : wAct P u j.1 = a.1) :
    sRefl P b a * u = u * sRefl P b j := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  ext m
  change (sRefl P b a * u) • m = (u * sRefl P b j) • m
  rw [mul_smul, mul_smul]
  change P.reflection a.1 (u • m) = u • P.reflection j.1 m
  rw [P.reflection_apply, P.reflection_apply, smul_sub, weylGroup_smul_comm, ← root_wAct, h, ← h,
    coroot'_wAct]

private lemma height_zsmul_add_zsmul {r r₁ r₂ : ι} {c₁ c₂ : ℤ}
    (h : P.root r = c₁ • P.root r₁ + c₂ • P.root r₂) :
    b.height r = c₁ * b.height r₁ + c₂ * b.height r₂ := by
  obtain ⟨f₁, -, -, hf₁⟩ := b.exists_root_eq_sum_int r₁
  obtain ⟨f₂, -, -, hf₂⟩ := b.exists_root_eq_sum_int r₂
  have hsum : P.root r = ∑ l ∈ b.support, (c₁ * f₁ l + c₂ * f₂ l) • P.root l := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← hf₁, ← hf₂, h]
  rw [b.height_eq_sum hsum, b.height_eq_sum hf₁, b.height_eq_sum hf₂,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma not_isPos_wAct_of_nonneg_comb {w : P.weylGroup} {i j : b.support}
    (hi : ¬ b.IsPos (wAct P w i.1)) (hj : ¬ b.IsPos (wAct P w j.1))
    {r : ι} {c₁ c₂ : ℤ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hpos : 0 < c₁ + c₂)
    (hroot : P.root r = (c₁ : ℚ) • P.root i.1 + (c₂ : ℚ) • P.root j.1) :
    ¬ b.IsPos (wAct P w r) := by
  have h1 : b.height (wAct P w i.1) < 0 := by
    have hne := b.height_ne_zero (wAct P w i.1)
    rw [RootPairing.Base.isPos_iff] at hi
    omega
  have h2 : b.height (wAct P w j.1) < 0 := by
    have hne := b.height_ne_zero (wAct P w j.1)
    rw [RootPairing.Base.isPos_iff] at hj
    omega
  have hwr : P.root (wAct P w r) =
      c₁ • P.root (wAct P w i.1) + c₂ • P.root (wAct P w j.1) := by
    rw [root_wAct, hroot, smul_add, weylGroup_smul_comm, weylGroup_smul_comm, ← root_wAct,
      ← root_wAct, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  rw [RootPairing.Base.isPos_iff, height_zsmul_add_zsmul P b hwr]
  have hterm1 : c₁ * b.height (wAct P w i.1) ≤ -c₁ := by nlinarith
  have hterm2 : c₂ * b.height (wAct P w j.1) ≤ -c₂ := by nlinarith
  omega

section FinitePart

variable [Finite ι]

private noncomputable def invSet (w : P.weylGroup) : Finset ι := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  exact Finset.univ.filter fun r => b.IsPos r ∧ ¬ b.IsPos (wAct P w r)

private noncomputable def invCount (w : P.weylGroup) : ℕ :=
  (invSet P b w).card

private lemma mem_invSet {w : P.weylGroup} {r : ι} :
    r ∈ invSet P b w ↔ b.IsPos r ∧ ¬ b.IsPos (wAct P w r) := by
  classical
  simp [invSet]

private lemma invCount_one : invCount P b 1 = 0 := by
  rw [invCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_invSet, wAct_one] at hr
  exact hr.2 hr.1

end FinitePart

section CrystalPart

variable [P.IsCrystallographic]

private noncomputable def braidLen (i j : b.support) : ℕ :=
  let w := P.pairingIn ℤ i.1 j.1 * P.pairingIn ℤ j.1 i.1
  if w = 0 then 2 else if w = 1 then 3 else if w = 2 then 4 else 6

private lemma braidLen_symm (i j : b.support) : braidLen P b i j = braidLen P b j i := by
  simp only [braidLen, mul_comm (P.pairingIn ℤ i.1 j.1)]

private lemma reflection_pairing_eq (i j : b.support) :
    P.pairing i.1 j.1 = (P.pairingIn ℤ i.1 j.1 : ℚ) :=
  (P.algebraMap_pairingIn ℤ i.1 j.1).symm

end CrystalPart

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced]

private lemma reflectionPerm_pos_ne_self {i : b.support} {r : ι}
    (hr : b.IsPos r) (hri : r ≠ i.1) :
    b.IsPos (P.reflectionPerm i.1 r) ∧ P.reflectionPerm i.1 r ≠ i.1 := by
  refine ⟨hr.reflectionPerm i.2 hri, fun heq => ?_⟩
  let := P.indexNeg
  have hr_eq : r = -i.1 := by
    change r = P.reflectionPerm i.1 i.1
    rw [← P.reflectionPerm_self i.1 r, heq]
  have hneg : b.IsPos (-i.1) := hr_eq ▸ hr
  exact ((RootPairing.Base.IsPos.neg_iff_not b i.1).mp hneg) (b.isPos_of_mem_support i.2)

private lemma invSet_erase_card_mul_sRefl (w : P.weylGroup) (i : b.support) :
    letI := Classical.decEq ι
    ((invSet P b (w * sRefl P b i)).erase i.1).card = ((invSet P b w).erase i.1).card := by
  classical
  refine Finset.card_bij (fun r _ => P.reflectionPerm i.1 r) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_erase, mem_invSet] at hr ⊢
    obtain ⟨hri, hpos, hneg⟩ := hr
    obtain ⟨hpos', hne'⟩ := reflectionPerm_pos_ne_self P b hpos hri
    refine ⟨hne', hpos', ?_⟩
    rwa [wAct_mul, wAct_sRefl] at hneg
  · intro r₁ _ r₂ _ heq
    exact (P.reflectionPerm i.1).injective heq
  · intro r' hr'
    rw [Finset.mem_erase, mem_invSet] at hr'
    obtain ⟨hri', hpos', hneg'⟩ := hr'
    obtain ⟨hpos, hne⟩ := reflectionPerm_pos_ne_self P b hpos' hri'
    refine ⟨P.reflectionPerm i.1 r', ?_, P.reflectionPerm_self i.1 r'⟩
    rw [Finset.mem_erase, mem_invSet, wAct_mul, wAct_sRefl, P.reflectionPerm_self]
    exact ⟨hne, hpos, hneg'⟩

private lemma invCount_mul_sRefl_pos (w : P.weylGroup) (i : b.support)
    (h : b.IsPos (wAct P w i.1)) :
    invCount P b (w * sRefl P b i) = invCount P b w + 1 := by
  classical
  let := P.indexNeg
  have hnot : i.1 ∉ invSet P b w := by
    rw [mem_invSet]; exact fun hc => hc.2 h
  have hmem : i.1 ∈ invSet P b (w * sRefl P b i) := by
    rw [mem_invSet, wAct_mul, wAct_sRefl]
    refine ⟨b.isPos_of_mem_support i.2, ?_⟩
    change ¬ b.IsPos (wAct P w (-i.1))
    rw [wAct_neg, RootPairing.Base.IsPos.neg_iff_not b]
    exact not_not.mpr h
  have h1 := Finset.card_erase_add_one hmem
  have h2 : ((invSet P b w).erase i.1).card = (invSet P b w).card := by
    rw [Finset.erase_eq_of_notMem hnot]
  rw [invCount, invCount, ← h1, invSet_erase_card_mul_sRefl, h2]

private lemma invCount_mul_sRefl_neg (w : P.weylGroup) (i : b.support)
    (h : ¬ b.IsPos (wAct P w i.1)) :
    invCount P b (w * sRefl P b i) + 1 = invCount P b w := by
  let := P.indexNeg
  have hpos : b.IsPos (wAct P (w * sRefl P b i) i.1) := by
    rw [wAct_mul, wAct_sRefl]
    change b.IsPos (wAct P w (-i.1))
    rw [wAct_neg, RootPairing.Base.IsPos.neg_iff_not b]
    exact h
  have hback := invCount_mul_sRefl_pos P b (w * sRefl P b i) i hpos
  rw [mul_assoc, sRefl_mul_self, mul_one] at hback
  exact hback.symm

private lemma invCount_weylWordProd_le (ω : List b.support) :
    invCount P b (weylWordProd P b ω) ≤ ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp [weylWordProd_nil, invCount_one]
  | append_singleton u i ih =>
    rw [weylWordProd_append, weylWordProd_singleton, List.length_append, List.length_singleton]
    by_cases h : b.IsPos (wAct P (weylWordProd P b u) i.1)
    · rw [invCount_mul_sRefl_pos P b _ i h]; omega
    · have := invCount_mul_sRefl_neg P b _ i h; omega

private lemma exchange_condition (ω : List b.support) (j : b.support)
    (h : ¬ b.IsPos (wAct P (weylWordProd P b ω) j.1)) :
    ∃ k < ω.length, weylWordProd P b ω * sRefl P b j = weylWordProd P b (ω.eraseIdx k) := by
  induction ω with
  | nil =>
    rw [weylWordProd_nil, wAct_one] at h
    exact absurd (b.isPos_of_mem_support j.2) h
  | cons a u ih =>
    rw [weylWordProd_cons, wAct_mul, wAct_sRefl] at h
    by_cases hu : b.IsPos (wAct P (weylWordProd P b u) j.1)
    · have heq : wAct P (weylWordProd P b u) j.1 = a.1 := by
        by_contra hne
        exact h (hu.reflectionPerm a.2 hne)
      refine ⟨0, by simp, ?_⟩
      simp only [List.eraseIdx_cons_zero, weylWordProd_cons]
      rw [conj_sRefl P b (weylWordProd P b u) a j heq, mul_assoc, sRefl_mul_self, mul_one]
    · obtain ⟨k, hk, hprod⟩ := ih hu
      refine ⟨k + 1, by simp; omega, ?_⟩
      simp only [List.eraseIdx_cons_succ, weylWordProd_cons, mul_assoc, hprod]

private lemma weylWordProd_eq_one_of_invCount_zero :
    ∀ (n : ℕ) (ω : List b.support), ω.length = n →
      invCount P b (weylWordProd P b ω) = 0 → weylWordProd P b ω = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ω hlen h0
    cases ω using List.reverseRecOn with
    | nil => rfl
    | append_singleton u j =>
      have hw : weylWordProd P b (u ++ [j]) = weylWordProd P b u * sRefl P b j := by
        rw [weylWordProd_append, weylWordProd_singleton]
      have hj_pos : b.IsPos (wAct P (weylWordProd P b (u ++ [j])) j.1) := by
        by_contra hneg
        have hmem : j.1 ∈ invSet P b (weylWordProd P b (u ++ [j])) :=
          (mem_invSet P b).mpr ⟨b.isPos_of_mem_support j.2, hneg⟩
        have hpos : 0 < invCount P b (weylWordProd P b (u ++ [j])) :=
          Finset.card_pos.mpr ⟨j.1, hmem⟩
        omega
      have hu_neg : ¬ b.IsPos (wAct P (weylWordProd P b u) j.1) := by
        let := P.indexNeg
        rw [hw, wAct_mul, wAct_sRefl] at hj_pos
        change b.IsPos (wAct P (weylWordProd P b u) (-j.1)) at hj_pos
        rw [wAct_neg, RootPairing.Base.IsPos.neg_iff_not b] at hj_pos
        exact hj_pos
      obtain ⟨k, hk, hprod⟩ := exchange_condition P b u j hu_neg
      have hlen' : (u.eraseIdx k).length < n := by
        rw [List.length_eraseIdx_of_lt hk]
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      rw [hw, hprod] at h0 ⊢
      exact ih (u.eraseIdx k).length hlen' (u.eraseIdx k) rfl h0

omit [P.IsReduced] in
private lemma exists_neg_simple_of_invCount_pos {w : P.weylGroup} (h : 0 < invCount P b w) :
    ∃ i : b.support, ¬ b.IsPos (wAct P w i.1) := by
  by_contra hall
  push Not at hall
  have hpos_all : ∀ r : ι, b.IsPos r → b.IsPos (wAct P w r) := by
    intro r hr
    refine hr.induction_on_add (p := fun t => b.IsPos (wAct P w t)) (fun i hi => hall ⟨i, hi⟩) ?_
    intro x y z hxyz hx hy
    refine hx.add (hall ⟨y, hy⟩) ?_
    rw [root_wAct, root_wAct, root_wAct, hxyz, smul_add]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp h
  rw [mem_invSet] at hr
  exact hr.2 (hpos_all r hr.1)

private lemma exists_word_of_length_invCount :
    ∀ (m : ℕ) (w : P.weylGroup), (∃ ω₀, weylWordProd P b ω₀ = w) → invCount P b w = m →
      ∃ ω : List b.support, ω.length = m ∧ weylWordProd P b ω = w := by
  intro m
  induction m with
  | zero =>
    intro w ⟨ω₀, hω₀⟩ h0
    subst hω₀
    exact ⟨[], rfl, (weylWordProd_eq_one_of_invCount_zero P b ω₀.length ω₀ rfl h0).symm⟩
  | succ m ih =>
    intro w ⟨ω₀, hω₀⟩ hm
    obtain ⟨i, hi⟩ := exists_neg_simple_of_invCount_pos P b (by rw [hm]; exact Nat.zero_lt_succ m)
    have hdrop := invCount_mul_sRefl_neg P b w i hi
    have hmem' : ∃ ω₁, weylWordProd P b ω₁ = w * sRefl P b i :=
      ⟨ω₀ ++ [i], by rw [weylWordProd_append, weylWordProd_singleton, hω₀]⟩
    obtain ⟨ω', hlen', hprod'⟩ := ih (w * sRefl P b i) hmem' (by omega)
    refine ⟨ω' ++ [i], by simp [hlen'], ?_⟩
    rw [weylWordProd_append, weylWordProd_singleton, hprod', mul_assoc, sRefl_mul_self, mul_one]

private lemma isReducedWord_iff (ω : List b.support) :
    IsReducedWord P b ω ↔ ω.length = invCount P b (weylWordProd P b ω) := by
  constructor
  · intro hred
    obtain ⟨ω', hlen', hprod'⟩ :=
      exists_word_of_length_invCount P b (invCount P b (weylWordProd P b ω))
        (weylWordProd P b ω) ⟨ω, rfl⟩ rfl
    have h1 := hred ω' hprod'
    have h2 := invCount_weylWordProd_le P b ω
    omega
  · intro hlen ω' hprod'
    rw [hlen, ← hprod']
    exact invCount_weylWordProd_le P b ω'

private lemma isReducedWord_append_singleton_iff (u : List b.support) (i : b.support) :
    IsReducedWord P b (u ++ [i]) ↔
      IsReducedWord P b u ∧ b.IsPos (wAct P (weylWordProd P b u) i.1) := by
  rw [isReducedWord_iff, isReducedWord_iff, weylWordProd_append, weylWordProd_singleton,
    List.length_append, List.length_singleton]
  have hle := invCount_weylWordProd_le P b u
  by_cases h : b.IsPos (wAct P (weylWordProd P b u) i.1)
  · rw [invCount_mul_sRefl_pos P b _ i h]; simp [h]
  · have hneg := invCount_mul_sRefl_neg P b _ i h
    simp only [h, and_false, iff_false]
    omega

/-! #### Rank-2 braid words, braid relations, and alternating descent -/

private lemma pairingIn_pair_of_ne {i j : b.support} (hij : i ≠ j) :
    (P.pairingIn ℤ i.1 j.1, P.pairingIn ℤ j.1 i.1) = (0, 0) ∨
    (P.pairingIn ℤ i.1 j.1, P.pairingIn ℤ j.1 i.1) = (-1, -1) ∨
    (P.pairingIn ℤ i.1 j.1, P.pairingIn ℤ j.1 i.1) = (-1, -2) ∨
    (P.pairingIn ℤ i.1 j.1, P.pairingIn ℤ j.1 i.1) = (-2, -1) ∨
    (P.pairingIn ℤ i.1 j.1, P.pairingIn ℤ j.1 i.1) = (-1, -3) ∨
    (P.pairingIn ℤ i.1 j.1, P.pairingIn ℤ j.1 i.1) = (-3, -1) := by
  have hne1 : P.root i.1 ≠ P.root j.1 := fun h => hij (Subtype.ext (P.root.injective h))
  have hne2 : P.root i.1 ≠ -P.root j.1 := by
    intro h
    let := P.indexNeg
    have heq : i.1 = -j.1 := P.root.injective (by simp [h])
    have hi : b.IsPos i.1 := b.isPos_of_mem_support i.2
    rw [heq, RootPairing.Base.IsPos.neg_iff_not b] at hi
    exact hi (b.isPos_of_mem_support j.2)
  have hset := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i.1 j.1 hne1 hne2
  have hle1 : P.pairingIn ℤ i.1 j.1 ≤ 0 := b.cartanMatrix_le_zero_of_ne i j hij
  have hle2 : P.pairingIn ℤ j.1 i.1 ≤ 0 := b.cartanMatrix_le_zero_of_ne j i hij.symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hset
  rcases hset with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
    | omega
    | (simp only [Prod.mk.injEq, h1, h2]; tauto)

private def altEnd {I : Type*} (i j : I) : ℕ → List I
  | 0 => []
  | m + 1 => altEnd j i m ++ [i]

private lemma altEnd_2 {I : Type*} (i j : I) : altEnd i j 2 = [j, i] := rfl
private lemma altEnd_3 {I : Type*} (i j : I) : altEnd i j 3 = [i, j, i] := rfl
private lemma altEnd_4 {I : Type*} (i j : I) : altEnd i j 4 = [j, i, j, i] := rfl
private lemma altEnd_6 {I : Type*} (i j : I) : altEnd i j 6 = [j, i, j, i, j, i] := rfl

private lemma altEnd_length {I : Type*} (i j : I) : ∀ m, (altEnd i j m).length = m
  | 0 => rfl
  | m + 1 => by simp [altEnd, altEnd_length j i m]

private lemma weyl_braid_rel {i j : b.support} (hij : i ≠ j) :
    weylWordProd P b (altEnd i j (braidLen P b i j)) =
      weylWordProd P b (altEnd j i (braidLen P b i j)) := by
  have hpairs := pairingIn_pair_of_ne P b hij
  have hpi : P.pairing i.1 j.1 = (P.pairingIn ℤ i.1 j.1 : ℚ) := reflection_pairing_eq P b i j
  have hpj : P.pairing j.1 i.1 = (P.pairingIn ℤ j.1 i.1 : ℚ) := reflection_pairing_eq P b j i
  have hri : ∀ v : M, P.reflection i.1 v = v - (P.coroot' i.1 v) • P.root i.1 :=
    P.reflection_apply i.1
  have hrj : ∀ v : M, P.reflection j.1 v = v - (P.coroot' j.1 v) • P.root j.1 :=
    P.reflection_apply j.1
  have hci_i : P.coroot' i.1 (P.root i.1) = 2 := by simp
  have hcj_j : P.coroot' j.1 (P.root j.1) = 2 := by simp
  have hci_j : P.coroot' i.1 (P.root j.1) = (P.pairingIn ℤ j.1 i.1 : ℚ) := by
    rw [P.root_coroot'_eq_pairing, hpj]
  have hcj_i : P.coroot' j.1 (P.root i.1) = (P.pairingIn ℤ i.1 j.1 : ℚ) := by
    rw [P.root_coroot'_eq_pairing, hpi]
  rcases hpairs with h | h | h | h | h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 2 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_2, altEnd_2]
    apply Subtype.ext; apply RootPairing.Equiv.weightHom_injective P; ext v
    change (sRefl P b j * (sRefl P b i * 1)) • v = (sRefl P b i * (sRefl P b j * 1)) • v
    simp only [mul_one, mul_smul, sRefl, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul]
    simp only [hri, hrj, map_sub, map_smul, smul_eq_mul, hci_j, hcj_i, h1, h2, Int.cast_zero]
    module
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 3 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_3, altEnd_3]
    apply Subtype.ext; apply RootPairing.Equiv.weightHom_injective P; ext v
    change (sRefl P b i * (sRefl P b j * (sRefl P b i * 1))) • v =
      (sRefl P b j * (sRefl P b i * (sRefl P b j * 1))) • v
    simp only [mul_one, mul_smul, sRefl, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul]
    simp only [hri, hrj, map_sub, map_smul, smul_eq_mul, hci_i, hcj_j, hci_j, hcj_i, h1, h2,
      Int.cast_neg, Int.cast_one]
    module
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 4 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_4, altEnd_4]
    apply Subtype.ext; apply RootPairing.Equiv.weightHom_injective P; ext v
    change (sRefl P b j * (sRefl P b i * (sRefl P b j * (sRefl P b i * 1)))) • v =
      (sRefl P b i * (sRefl P b j * (sRefl P b i * (sRefl P b j * 1)))) • v
    simp only [mul_one, mul_smul, sRefl, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul]
    simp only [hri, hrj, map_sub, map_smul, smul_eq_mul, hci_i, hcj_j, hci_j, hcj_i, h1, h2,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    module
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 4 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_4, altEnd_4]
    apply Subtype.ext; apply RootPairing.Equiv.weightHom_injective P; ext v
    change (sRefl P b j * (sRefl P b i * (sRefl P b j * (sRefl P b i * 1)))) • v =
      (sRefl P b i * (sRefl P b j * (sRefl P b i * (sRefl P b j * 1)))) • v
    simp only [mul_one, mul_smul, sRefl, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul]
    simp only [hri, hrj, map_sub, map_smul, smul_eq_mul, hci_i, hcj_j, hci_j, hcj_i, h1, h2,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    module
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 6 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_6, altEnd_6]
    apply Subtype.ext; apply RootPairing.Equiv.weightHom_injective P; ext v
    change (sRefl P b j * (sRefl P b i * (sRefl P b j *
      (sRefl P b i * (sRefl P b j * (sRefl P b i * 1)))))) • v =
      (sRefl P b i * (sRefl P b j * (sRefl P b i *
      (sRefl P b j * (sRefl P b i * (sRefl P b j * 1)))))) • v
    simp only [mul_one, mul_smul, sRefl, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul]
    simp only [hri, hrj, map_sub, map_smul, smul_eq_mul, hci_i, hcj_j, hci_j, hcj_i, h1, h2,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    module
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 6 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_6, altEnd_6]
    apply Subtype.ext; apply RootPairing.Equiv.weightHom_injective P; ext v
    change (sRefl P b j * (sRefl P b i * (sRefl P b j *
      (sRefl P b i * (sRefl P b j * (sRefl P b i * 1)))))) • v =
      (sRefl P b i * (sRefl P b j * (sRefl P b i *
      (sRefl P b j * (sRefl P b i * (sRefl P b j * 1)))))) • v
    simp only [mul_one, mul_smul, sRefl, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul]
    simp only [hri, hrj, map_sub, map_smul, smul_eq_mul, hci_i, hcj_j, hci_j, hcj_i, h1, h2,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    module

private lemma weylWordProd_altEnd_mul_self {i j : b.support} (hij : i ≠ j) :
    weylWordProd P b (altEnd i j (braidLen P b i j)) *
      weylWordProd P b (altEnd i j (braidLen P b i j)) = 1 := by
  have hrev_prod : ∀ m (a c : b.support),
      weylWordProd P b (altEnd a c m) * weylWordProd P b (altEnd a c m).reverse = 1 := by
    intro m
    induction m with
    | zero => intro a c; simp [altEnd, weylWordProd_nil]
    | succ m ih =>
      intro a c
      simp only [altEnd, List.reverse_append, List.reverse_singleton, List.singleton_append,
        weylWordProd_append, weylWordProd_cons, weylWordProd_nil, mul_one]
      calc weylWordProd P b (altEnd c a m) * sRefl P b a *
            (sRefl P b a * weylWordProd P b (altEnd c a m).reverse)
          = weylWordProd P b (altEnd c a m) * (sRefl P b a * sRefl P b a) *
              weylWordProd P b (altEnd c a m).reverse := by simp only [mul_assoc]
        _ = weylWordProd P b (altEnd c a m) * weylWordProd P b (altEnd c a m).reverse := by
            rw [sRefl_mul_self, mul_one]
        _ = 1 := ih c a
  have hbr := weyl_braid_rel P b hij
  have hm : braidLen P b i j = 2 ∨ braidLen P b i j = 3 ∨
      braidLen P b i j = 4 ∨ braidLen P b i j = 6 := by
    simp only [braidLen]
    split_ifs <;> tauto
  rcases hm with hm | hm | hm | hm
  · rw [hm] at hbr ⊢
    have hrev : (altEnd i j 2).reverse = altEnd j i 2 := rfl
    rw [hbr]; nth_rw 1 [← hbr]; rw [← hrev]; exact hrev_prod 2 i j
  · rw [hm]
    have hrev : (altEnd i j 3).reverse = altEnd i j 3 := rfl
    nth_rw 2 [← hrev]; exact hrev_prod 3 i j
  · rw [hm] at hbr ⊢
    have hrev : (altEnd i j 4).reverse = altEnd j i 4 := rfl
    rw [hbr]; nth_rw 1 [← hbr]; rw [← hrev]; exact hrev_prod 4 i j
  · rw [hm] at hbr ⊢
    have hrev : (altEnd i j 6).reverse = altEnd j i 6 := rfl
    rw [hbr]; nth_rw 1 [← hbr]; rw [← hrev]; exact hrev_prod 6 i j

private lemma invCount_mul_altEnd {w : P.weylGroup} {i j : b.support} (hij : i ≠ j)
    (hi : ¬ b.IsPos (wAct P w i.1)) (hj : ¬ b.IsPos (wAct P w j.1)) :
    invCount P b (w * weylWordProd P b (altEnd i j (braidLen P b i j))) + braidLen P b i j =
      invCount P b w := by
  have hpairs := pairingIn_pair_of_ne P b hij
  have hpi : P.pairing i.1 j.1 = (P.pairingIn ℤ i.1 j.1 : ℚ) := reflection_pairing_eq P b i j
  have hpj : P.pairing j.1 i.1 = (P.pairingIn ℤ j.1 i.1 : ℚ) := reflection_pairing_eq P b j i
  have hsi_j : P.reflection i.1 (P.root j.1) =
      P.root j.1 - (P.pairingIn ℤ j.1 i.1 : ℚ) • P.root i.1 := by
    rw [P.reflection_apply_root, hpj]
  have hsj_i : P.reflection j.1 (P.root i.1) =
      P.root i.1 - (P.pairingIn ℤ i.1 j.1 : ℚ) • P.root j.1 := by
    rw [P.reflection_apply_root, hpi]
  have hsi_i : P.reflection i.1 (P.root i.1) = -P.root i.1 := P.reflection_apply_self i.1
  have hsj_j : P.reflection j.1 (P.root j.1) = -P.root j.1 := P.reflection_apply_self j.1
  have hstep : ∀ (u : P.weylGroup) (a : b.support) (c₁ c₂ : ℤ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      P.root (wAct P u a.1) = (c₁ : ℚ) • P.root i.1 + (c₂ : ℚ) • P.root j.1 →
      invCount P b (w * (u * sRefl P b a)) + 1 = invCount P b (w * u) := by
    intro u a c₁ c₂ hc₁ hc₂ hpos hroot
    rw [← mul_assoc]
    refine invCount_mul_sRefl_neg P b (w * u) a ?_
    rw [wAct_mul]
    exact not_isPos_wAct_of_nonneg_comb P b hi hj hc₁ hc₂ hpos hroot
  rcases hpairs with h | h | h | h | h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 2 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_2]
    simp only [weylWordProd_cons, weylWordProd_nil, mul_one]
    have d1 : invCount P b (w * sRefl P b j) + 1 = invCount P b w :=
      invCount_mul_sRefl_neg P b w j hj
    have d2 := hstep (sRefl P b j) i 1 0 (by omega) (by omega) (by omega) (by
      rw [wAct_sRefl, P.root_reflectionPerm, hsj_i, h1]; simp)
    omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 3 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_3]
    simp only [weylWordProd_cons, weylWordProd_nil, mul_one]
    have d1 : invCount P b (w * sRefl P b i) + 1 = invCount P b w :=
      invCount_mul_sRefl_neg P b w i hi
    have d2 := hstep (sRefl P b i) j 1 1 (by omega) (by omega) (by omega) (by
      rw [wAct_sRefl, P.root_reflectionPerm, hsi_j, h2]; simp [add_comm])
    have d3 := hstep (sRefl P b i * sRefl P b j) i 0 1 (by omega) (by omega) (by omega) (by
      rw [wAct_mul, wAct_sRefl, wAct_sRefl, P.root_reflectionPerm, P.root_reflectionPerm,
        hsj_i, map_sub, map_smul, hsi_i, hsi_j, h1, h2]; simp)
    rw [← mul_assoc (sRefl P b i)]
    omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 4 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_4]
    simp only [weylWordProd_cons, weylWordProd_nil, mul_one]
    have d1 : invCount P b (w * sRefl P b j) + 1 = invCount P b w :=
      invCount_mul_sRefl_neg P b w j hj
    have d2 := hstep (sRefl P b j) i 1 1 (by omega) (by omega) (by omega) (by
      rw [wAct_sRefl, P.root_reflectionPerm, hsj_i, h1]; simp)
    have d3 := hstep (sRefl P b j * sRefl P b i) j 2 1 (by omega) (by omega) (by omega) (by
      rw [wAct_mul, wAct_sRefl, wAct_sRefl, P.root_reflectionPerm, P.root_reflectionPerm,
        hsi_j, map_sub, map_smul, hsj_j, hsj_i, h1, h2]; simp; module)
    have d4 := hstep (sRefl P b j * sRefl P b i * sRefl P b j) i 1 0
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have hassoc : sRefl P b j * (sRefl P b i * (sRefl P b j * sRefl P b i)) =
        sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i := by simp only [mul_assoc]
    rw [hassoc]
    omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 4 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_4]
    simp only [weylWordProd_cons, weylWordProd_nil, mul_one]
    have d1 : invCount P b (w * sRefl P b j) + 1 = invCount P b w :=
      invCount_mul_sRefl_neg P b w j hj
    have d2 := hstep (sRefl P b j) i 1 2 (by omega) (by omega) (by omega) (by
      rw [wAct_sRefl, P.root_reflectionPerm, hsj_i, h1]; simp)
    have d3 := hstep (sRefl P b j * sRefl P b i) j 1 1 (by omega) (by omega) (by omega) (by
      rw [wAct_mul, wAct_sRefl, wAct_sRefl, P.root_reflectionPerm, P.root_reflectionPerm,
        hsi_j, map_sub, map_smul, hsj_j, hsj_i, h1, h2]; simp; module)
    have d4 := hstep (sRefl P b j * sRefl P b i * sRefl P b j) i 1 0
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have hassoc : sRefl P b j * (sRefl P b i * (sRefl P b j * sRefl P b i)) =
        sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i := by simp only [mul_assoc]
    rw [hassoc]
    omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 6 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_6]
    simp only [weylWordProd_cons, weylWordProd_nil, mul_one]
    have d1 : invCount P b (w * sRefl P b j) + 1 = invCount P b w :=
      invCount_mul_sRefl_neg P b w j hj
    have d2 := hstep (sRefl P b j) i 1 1 (by omega) (by omega) (by omega) (by
      rw [wAct_sRefl, P.root_reflectionPerm, hsj_i, h1]; simp)
    have d3 := hstep (sRefl P b j * sRefl P b i) j 3 2 (by omega) (by omega) (by omega) (by
      simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsi_j, hsj_i,
        map_sub, map_smul, hsj_j, h1, h2]; simp; module)
    have d4 := hstep (sRefl P b j * sRefl P b i * sRefl P b j) i 2 1
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have d5 := hstep (sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i) j 3 1
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have d6 := hstep (sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i * sRefl P b j) i 1 0
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have hassoc : sRefl P b j * (sRefl P b i * (sRefl P b j *
        (sRefl P b i * (sRefl P b j * sRefl P b i)))) =
        sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i := by
      simp only [mul_assoc]
    rw [hassoc]
    omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : braidLen P b i j = 6 := by simp [braidLen, h1, h2]
    rw [hlen, altEnd_6]
    simp only [weylWordProd_cons, weylWordProd_nil, mul_one]
    have d1 : invCount P b (w * sRefl P b j) + 1 = invCount P b w :=
      invCount_mul_sRefl_neg P b w j hj
    have d2 := hstep (sRefl P b j) i 1 3 (by omega) (by omega) (by omega) (by
      rw [wAct_sRefl, P.root_reflectionPerm, hsj_i, h1]; simp)
    have d3 := hstep (sRefl P b j * sRefl P b i) j 1 2 (by omega) (by omega) (by omega) (by
      simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsi_j, hsj_i,
        map_sub, map_smul, hsj_j, h1, h2]; simp; module)
    have d4 := hstep (sRefl P b j * sRefl P b i * sRefl P b j) i 2 3
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have d5 := hstep (sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i) j 1 1
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have d6 := hstep (sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i * sRefl P b j) i 1 0
      (by omega) (by omega) (by omega) (by
        simp only [wAct_mul, wAct_sRefl, P.root_reflectionPerm, hsj_i, hsi_j,
          map_sub, map_smul, map_neg, hsi_i, hsj_j, h1, h2]; simp; module)
    have hassoc : sRefl P b j * (sRefl P b i * (sRefl P b j *
        (sRefl P b i * (sRefl P b j * sRefl P b i)))) =
        sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i * sRefl P b j * sRefl P b i := by
      simp only [mul_assoc]
    rw [hassoc]
    omega

/-! #### Braid equivalence and Matsumoto's theorem -/

private inductive BraidStep : List b.support → List b.support → Prop
  | step (u v : List b.support) {i j : b.support} (hij : i ≠ j) :
      BraidStep (u ++ altEnd i j (braidLen P b i j) ++ v)
        (u ++ altEnd j i (braidLen P b i j) ++ v)

private def BraidEquiv : List b.support → List b.support → Prop :=
  Relation.EqvGen (BraidStep P b)

omit [Finite ι] [P.IsReduced] in
private lemma braidEquiv_append_right {ω₁ ω₂ : List b.support} (h : BraidEquiv P b ω₁ ω₂)
    (z : List b.support) : BraidEquiv P b (ω₁ ++ z) (ω₂ ++ z) := by
  induction h with
  | rel _ _ hr =>
    cases hr with
    | step u v hij =>
      refine Relation.EqvGen.rel _ _ ?_
      simpa only [List.append_assoc] using BraidStep.step (P := P) (b := b) u (v ++ z) hij
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma matsumoto_braidEquiv :
    ∀ (n : ℕ) (ω₁ ω₂ : List b.support),
      ω₁.length = n → IsReducedWord P b ω₁ → IsReducedWord P b ω₂ →
      weylWordProd P b ω₁ = weylWordProd P b ω₂ →
      BraidEquiv P b ω₁ ω₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ω₁ ω₂ hlen₁ hred₁ hred₂ heq
    have hlen₂ : ω₂.length = n := by
      rw [(isReducedWord_iff P b ω₂).mp hred₂, ← heq, ← (isReducedWord_iff P b ω₁).mp hred₁, hlen₁]
    cases n with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero hlen₁, List.eq_nil_of_length_eq_zero hlen₂]
      exact Relation.EqvGen.refl []
    | succ m =>
      have hne₁ : ω₁ ≠ [] := fun h => by simp [h] at hlen₁
      have hne₂ : ω₂ ≠ [] := fun h => by simp [h] at hlen₂
      cases ω₁ using List.reverseRecOn with
      | nil => exact absurd rfl hne₁
      | append_singleton u₁ i =>
      cases ω₂ using List.reverseRecOn with
      | nil => exact absurd rfl hne₂
      | append_singleton u₂ j =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen₁ hlen₂
      obtain ⟨hred_u₁, hpos_i⟩ := (isReducedWord_append_singleton_iff P b u₁ i).mp hred₁
      obtain ⟨hred_u₂, hpos_j⟩ := (isReducedWord_append_singleton_iff P b u₂ j).mp hred₂
      by_cases hij : i = j
      · subst hij
        have heq_u : weylWordProd P b u₁ = weylWordProd P b u₂ := by
          have := congrArg (· * sRefl P b i) heq
          simpa only [weylWordProd_append, weylWordProd_singleton, mul_assoc, sRefl_mul_self,
            mul_one] using this
        exact braidEquiv_append_right P b (ih m (by omega) u₁ u₂ hlen₁ hred_u₁ hred_u₂ heq_u) [i]
      · set w := weylWordProd P b (u₁ ++ [i])
        have hwi_neg : ¬ b.IsPos (wAct P w i.1) := by
          let := P.indexNeg
          change ¬ b.IsPos (wAct P (weylWordProd P b (u₁ ++ [i])) i.1)
          rw [weylWordProd_append, weylWordProd_singleton, wAct_mul, wAct_sRefl]
          change ¬ b.IsPos (wAct P (weylWordProd P b u₁) (-i.1))
          rw [wAct_neg, RootPairing.Base.IsPos.neg_iff_not b, not_not]
          exact hpos_i
        have hwj_neg : ¬ b.IsPos (wAct P w j.1) := by
          let := P.indexNeg
          rw [show w = weylWordProd P b (u₂ ++ [j]) from heq,
            weylWordProd_append, weylWordProd_singleton, wAct_mul, wAct_sRefl]
          change ¬ b.IsPos (wAct P (weylWordProd P b u₂) (-j.1))
          rw [wAct_neg, RootPairing.Base.IsPos.neg_iff_not b, not_not]
          exact hpos_j
        set k := braidLen P b i j
        have hk_pos : 1 ≤ k := by
          simp only [k, braidLen]; split_ifs <;> omega
        have hinv_w : invCount P b w = m + 1 := by
          rw [← (isReducedWord_iff P b (u₁ ++ [i])).mp hred₁]
          simp [hlen₁]
        have hdrop := invCount_mul_altEnd P b hij hwi_neg hwj_neg
        set w' := w * weylWordProd P b (altEnd i j k)
        have hmem_w' : ∃ ω₀, weylWordProd P b ω₀ = w' :=
          ⟨u₁ ++ [i] ++ altEnd i j k, by rw [weylWordProd_append]⟩
        obtain ⟨v, hv_len, hv_prod⟩ :=
          exists_word_of_length_invCount P b (invCount P b w') w' hmem_w' rfl
        have hprod_ij : weylWordProd P b (v ++ altEnd i j k) = w := by
          rw [weylWordProd_append, hv_prod, mul_assoc,
            weylWordProd_altEnd_mul_self P b hij, mul_one]
        have hprod_ji : weylWordProd P b (v ++ altEnd j i k) = w := by
          rw [weylWordProd_append, hv_prod, ← weyl_braid_rel P b hij, mul_assoc,
            weylWordProd_altEnd_mul_self P b hij, mul_one]
        have hred_ij : IsReducedWord P b (v ++ altEnd i j k) := by
          rw [isReducedWord_iff, hprod_ij, List.length_append, hv_len, altEnd_length]
          exact hdrop
        have hred_ji : IsReducedWord P b (v ++ altEnd j i k) := by
          rw [isReducedWord_iff, hprod_ji, List.length_append, hv_len, altEnd_length]
          exact hdrop
        have halt_ij : altEnd i j k = altEnd j i (k - 1) ++ [i] := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, altEnd]
        have halt_ji : altEnd j i k = altEnd i j (k - 1) ++ [j] := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, altEnd]
        have hred_ij' : IsReducedWord P b (v ++ altEnd j i (k - 1)) := by
          rw [halt_ij, ← List.append_assoc] at hred_ij
          exact ((isReducedWord_append_singleton_iff P b _ i).mp hred_ij).1
        have hred_ji' : IsReducedWord P b (v ++ altEnd i j (k - 1)) := by
          rw [halt_ji, ← List.append_assoc] at hred_ji
          exact ((isReducedWord_append_singleton_iff P b _ j).mp hred_ji).1
        have heq_1 : weylWordProd P b u₁ = weylWordProd P b (v ++ altEnd j i (k - 1)) := by
          have h0 : weylWordProd P b (u₁ ++ [i]) =
              weylWordProd P b ((v ++ altEnd j i (k - 1)) ++ [i]) := by
            rw [List.append_assoc, ← halt_ij, hprod_ij]
          have := congrArg (· * sRefl P b i) h0
          simpa only [weylWordProd_append, weylWordProd_singleton, mul_assoc, sRefl_mul_self,
            mul_one] using this
        have heq_2 : weylWordProd P b (v ++ altEnd i j (k - 1)) = weylWordProd P b u₂ := by
          have h0 : weylWordProd P b ((v ++ altEnd i j (k - 1)) ++ [j]) =
              weylWordProd P b (u₂ ++ [j]) := by
            rw [List.append_assoc, ← halt_ji, hprod_ji, heq]
          have := congrArg (· * sRefl P b j) h0
          simpa only [weylWordProd_append, weylWordProd_singleton, mul_assoc, sRefl_mul_self,
            mul_one] using this
        have hstep1 : BraidEquiv P b (u₁ ++ [i]) (v ++ altEnd i j k) := by
          rw [halt_ij, ← List.append_assoc]
          exact braidEquiv_append_right P b
            (ih m (by omega) u₁ (v ++ altEnd j i (k - 1)) hlen₁ hred_u₁ hred_ij' heq_1) [i]
        have hstep2 : BraidEquiv P b (v ++ altEnd i j k) (v ++ altEnd j i k) := by
          refine Relation.EqvGen.rel _ _ ?_
          simpa using BraidStep.step (P := P) (b := b) v [] hij
        have hstep3 : BraidEquiv P b (v ++ altEnd j i k) (u₂ ++ [j]) := by
          rw [halt_ji, ← List.append_assoc]
          have hlen_ji' : (v ++ altEnd i j (k - 1)).length = m := by
            rw [List.length_append, hv_len, altEnd_length]; omega
          exact braidEquiv_append_right P b
            (ih m (by omega) (v ++ altEnd i j (k - 1)) u₂ hlen_ji' hred_ji' hred_u₂ heq_2) [j]
        exact Relation.EqvGen.trans _ _ _ hstep1 (Relation.EqvGen.trans _ _ _ hstep2 hstep3)

end Matsumoto

/-! ### Part 4: Combining rank-2 quantum Serre invariance with Matsumoto's theorem -/

section MainTheorem

private lemma wordSubmoduleProd_braid_eq
    {ι M N k : Type*} [Finite ι] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] [Field k]
    (P : RootPairing ι ℚ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {q : k} (hq0 : q ≠ 0) (hqn : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {d : b.support → ℕ} (hd_pos : ∀ i, 0 < d i)
    (S K_alg : b.support → Subalgebra k (Uq k q b.cartanMatrix.transpose d))
    (hS : ∀ i, (S i).toSubmodule =
      subAlg (k := k) (genE q b.cartanMatrix.transpose d i) * (K_alg i).toSubmodule)
    (hKE : ∀ i j, (K_alg i).toSubmodule * subAlg (k := k) (genE q b.cartanMatrix.transpose d j) =
      subAlg (k := k) (genE q b.cartanMatrix.transpose d j) * (K_alg i).toSubmodule)
    (hKK : ∀ i j, (K_alg i).toSubmodule * (K_alg j).toSubmodule =
      (K_alg j).toSubmodule * (K_alg i).toSubmodule)
    {ω₁ ω₂ : List b.support} (hred₁ : IsReducedWord P b ω₁) (hred₂ : IsReducedWord P b ω₂)
    (heq : weylWordProd P b ω₁ = weylWordProd P b ω₂) :
    wordSubmoduleProd S ω₁ = wordSubmoduleProd S ω₂ := by
  have hbraid : ∀ {i j : b.support}, i ≠ j →
      wordSubmoduleProd S (altEnd i j (braidLen P b i j)) =
        wordSubmoduleProd S (altEnd j i (braidLen P b i j)) := by
    intro i j hij
    obtain ⟨hf2, hf3, hf4, hf6⟩ :=
      braid_eq_of_factor S K_alg (genE q b.cartanMatrix.transpose d) hS hKE hKK
    have hv0 : ∀ a : b.support, q ^ d a ≠ 0 := fun a => pow_ne_zero (d a) hq0
    have hvn : ∀ (a : b.support) (n : ℕ), 0 < n → (q ^ d a) ^ n ≠ 1 := by
      intro a n hn
      rw [← pow_mul]
      exact hqn (d a * n) (Nat.mul_pos (hd_pos a) hn)
    have hAij : b.cartanMatrix.transpose i j = P.pairingIn ℤ j.1 i.1 := rfl
    have hAji : b.cartanMatrix.transpose j i = P.pairingIn ℤ i.1 j.1 := rfl
    rcases pairingIn_pair_of_ne P b hij with h | h | h | h | h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hlen : braidLen P b i j = 2 := by simp [braidLen, h1, h2]
      rw [hlen, altEnd_2, altEnd_2, hf2 i j, hf2 j i, hKK j i]
      have hcomm : genE q b.cartanMatrix.transpose d j * genE q b.cartanMatrix.transpose d i =
          genE q b.cartanMatrix.transpose d i * genE q b.cartanMatrix.transpose d j :=
        genE_comm_of_zero hij.symm (by rw [hAji, h1])
      rw [rank2_comm hcomm, rank2_comm hcomm.symm, Set.pair_comm]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hlen : braidLen P b i j = 3 := by simp [braidLen, h1, h2]
      rw [hlen, altEnd_3, altEnd_3, hf3 i j, hf3 j i, hKK i j]
      have hsi := genE_serre q b.cartanMatrix.transpose d hij (by rw [hAij, h2]; omega)
      have hsj := genE_serre q b.cartanMatrix.transpose d hij.symm (by rw [hAji, h1]; omega)
      rw [show (1 - b.cartanMatrix.transpose i j).toNat = 2 by rw [hAij, h2]; rfl] at hsi
      rw [show (1 - b.cartanMatrix.transpose j i).toNat = 2 by rw [hAji, h1]; rfl] at hsj
      rw [rank2_A2 (hv0 i) (hvn i) (hv0 j) (hvn j) hsi hsj,
        rank2_A2 (hv0 j) (hvn j) (hv0 i) (hvn i) hsj hsi, Set.pair_comm]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hlen : braidLen P b i j = 4 := by simp [braidLen, h1, h2]
      rw [hlen, altEnd_4, altEnd_4, hf4 i j, hf4 j i, hKK j i]
      have hsi := genE_serre q b.cartanMatrix.transpose d hij (by rw [hAij, h2]; omega)
      have hsj := genE_serre q b.cartanMatrix.transpose d hij.symm (by rw [hAji, h1]; omega)
      rw [show (1 - b.cartanMatrix.transpose i j).toNat = 3 by rw [hAij, h2]; rfl] at hsi
      rw [show (1 - b.cartanMatrix.transpose j i).toNat = 2 by rw [hAji, h1]; rfl] at hsj
      rw [rank2_B2 (hv0 j) (hvn j) (hv0 i) (hvn i) hsj hsi,
        rank2_B2_rev (hv0 j) (hvn j) (hv0 i) (hvn i) hsj hsi]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hlen : braidLen P b i j = 4 := by simp [braidLen, h1, h2]
      rw [hlen, altEnd_4, altEnd_4, hf4 i j, hf4 j i, hKK j i]
      have hsi := genE_serre q b.cartanMatrix.transpose d hij (by rw [hAij, h2]; omega)
      have hsj := genE_serre q b.cartanMatrix.transpose d hij.symm (by rw [hAji, h1]; omega)
      rw [show (1 - b.cartanMatrix.transpose i j).toNat = 2 by rw [hAij, h2]; rfl] at hsi
      rw [show (1 - b.cartanMatrix.transpose j i).toNat = 3 by rw [hAji, h1]; rfl] at hsj
      rw [rank2_B2_rev (hv0 i) (hvn i) (hv0 j) (hvn j) hsi hsj,
        rank2_B2 (hv0 i) (hvn i) (hv0 j) (hvn j) hsi hsj]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hlen : braidLen P b i j = 6 := by simp [braidLen, h1, h2]
      rw [hlen, altEnd_6, altEnd_6, hf6 i j, hf6 j i, hKK j i]
      have hsi := genE_serre q b.cartanMatrix.transpose d hij (by rw [hAij, h2]; omega)
      have hsj := genE_serre q b.cartanMatrix.transpose d hij.symm (by rw [hAji, h1]; omega)
      rw [show (1 - b.cartanMatrix.transpose i j).toNat = 4 by rw [hAij, h2]; rfl] at hsi
      rw [show (1 - b.cartanMatrix.transpose j i).toNat = 2 by rw [hAji, h1]; rfl] at hsj
      rw [rank2_G2 (hv0 j) (hvn j) (hv0 i) (hvn i) hsj hsi,
        rank2_G2_rev (hv0 j) (hvn j) (hv0 i) (hvn i) hsj hsi]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hlen : braidLen P b i j = 6 := by simp [braidLen, h1, h2]
      rw [hlen, altEnd_6, altEnd_6, hf6 i j, hf6 j i, hKK j i]
      have hsi := genE_serre q b.cartanMatrix.transpose d hij (by rw [hAij, h2]; omega)
      have hsj := genE_serre q b.cartanMatrix.transpose d hij.symm (by rw [hAji, h1]; omega)
      rw [show (1 - b.cartanMatrix.transpose i j).toNat = 2 by rw [hAij, h2]; rfl] at hsi
      rw [show (1 - b.cartanMatrix.transpose j i).toNat = 4 by rw [hAji, h1]; rfl] at hsj
      rw [rank2_G2_rev (hv0 i) (hvn i) (hv0 j) (hvn j) hsi hsj,
        rank2_G2 (hv0 i) (hvn i) (hv0 j) (hvn j) hsi hsj]
  have hbe := matsumoto_braidEquiv P b ω₁.length ω₁ ω₂ rfl hred₁ hred₂ heq
  clear hred₁ hred₂ heq
  induction hbe with
  | rel _ _ hr =>
    cases hr with
    | step u v hij =>
      simp only [wordSubmoduleProd_append, hbraid hij]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem main_proved
    {ι M N k : Type*} [Finite ι] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] [Field k]
    (P : RootPairing ι ℚ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (q : k) (hq0 : q ≠ 0) (hqn : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (d : b.support → ℕ) (hd_pos : ∀ i, 0 < d i)
    (_hd_symm : ∀ i j,
      (d i : ℤ) * b.cartanMatrix.transpose i j = (d j : ℤ) * b.cartanMatrix.transpose j i)
    (ω₁ ω₂ : List b.support)
    (hred₁ : IsReducedWord P b ω₁) (hred₂ : IsReducedWord P b ω₂)
    (heq : weylWordProd P b ω₁ = weylWordProd P b ω₂) :
    wordSubmoduleProd (uPlusSl2 k q b.cartanMatrix.transpose d) ω₁ =
      wordSubmoduleProd (uPlusSl2 k q b.cartanMatrix.transpose d) ω₂ ∧
    wordSubmoduleProd (uPlusSl2Inv k q b.cartanMatrix.transpose d) ω₁ =
      wordSubmoduleProd (uPlusSl2Inv k q b.cartanMatrix.transpose d) ω₂ := by
  constructor
  · obtain ⟨hS, hKE, hKK⟩ := uPlusSl2_factor (k := k) hq0 b.cartanMatrix.transpose d
    exact wordSubmoduleProd_braid_eq P b hq0 hqn hd_pos _ _ hS hKE hKK hred₁ hred₂ heq
  · obtain ⟨hS, hKE, hKK⟩ := uPlusSl2Inv_factor (k := k) hq0 b.cartanMatrix.transpose d
    exact wordSubmoduleProd_braid_eq P b hq0 hqn hd_pos _ _ hS hKE hKK hred₁ hred₂ heq

end MainTheorem

end MO416567Proof

theorem OMA.solution : type_of% @OMA.S_mo_416567.main := by
  intro ι M N k _ _ _ _ _ _ P _ _ b q hq0 hqn d hd_pos hd_symm ω₁ ω₂ hred₁ hred₂ heq
  exact MO416567Proof.main_proved P b q hq0 hqn d hd_pos hd_symm ω₁ ω₂ hred₁ hred₂ heq
