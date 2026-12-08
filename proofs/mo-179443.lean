import OMAStatements.S_mo_179443

open scoped BigOperators
open Finset

namespace OMA.S_mo_179443

private abbrev M (n : ℕ) := Fin n → Bool
private abbrev B (n : ℕ) := M n × M n
private abbrev S (n : ℕ) := (Fin n × M n) × M n

private lemma cM (n : ℕ) : Fintype.card (M n) = 2 ^ n := by simp [M]
private lemma cB (n : ℕ) : Fintype.card (B n) = 4 ^ n := by rw [Fintype.card_prod, cM, ← mul_pow]; rfl

private lemma stLe {α β : Type} [Fintype β] (g : β → Gate α) (k : ℕ) (h : ∀ i, (g i).cost ≤ k) :
    (Circuit.stage inferInstance g).cost ≤ Fintype.card β * k :=
  (sum_le_sum fun i _ => h i).trans_eq (by rw [sum_const, smul_eq_mul]; rfl)

private def subS : (n : ℕ) → Circuit (Fin n) (M n)
  | 0 => .stage inferInstance fun _ => .zero
  | n + 1 => .seq (.wire (Sum.elim (fun _ : Unit => 0) Fin.succ))
      (.seq (.keep (subS n)) (.stage inferInstance fun s =>
        if s 0 then .add (.inl ()) (.inr (Fin.tail s)) else .copy (.inr (Fin.tail s))))

private lemma subEv (n : ℕ) (x : Fin n → ℂ) (s : M n) :
    (subS n).eval x s = ∑ i : Fin n, if s i then x i else 0 := by
  induction n with
  | zero => simp [subS, Circuit.eval, Gate.eval]
  | succ n ih =>
    rw [Fin.sum_univ_succ]; simp only [subS, Circuit.eval, Sum.elim_inl, Sum.elim_inr]
    cases s 0 <;> simp [Gate.eval, ih, Fin.tail] <;> rfl

private lemma subC (n : ℕ) : (subS n).cost ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp [subS, Circuit.cost, Gate.cost]
  | succ n ih =>
    simp only [subS, Circuit.cost, zero_add]
    have h : (Circuit.stage inferInstance (fun s : M (n + 1) =>
        if s 0 then Gate.add (Sum.inl ()) (Sum.inr (Fin.tail s)) else Gate.copy (Sum.inr (Fin.tail s)))).cost ≤ 2 ^ (n + 1) := by
      simpa [cM] using stLe (fun s : M (n + 1) =>
        if s 0 then Gate.add (Sum.inl ()) (Sum.inr (Fin.tail s)) else Gate.copy (Sum.inr (Fin.tail s))) 1 fun s => by split <;> simp [Gate.cost]
    simp only [Circuit.cost] at h; rw [pow_succ] at h ⊢; omega

private def conjC (n : ℕ) : Circuit (Input n) (Input n ⊕ Entry n) :=
  .stage inferInstance (Sum.elim Gate.copy fun ij => .conj (.inl ij))
private def entC (n : ℕ) : Circuit (Input n ⊕ Entry n) ((Fin n × Fin n) × Fin n) :=
  .stage inferInstance fun ((l, j), k) => .prod [.inl (.inl (j, l)), .inr (k, l), .inl (.inr (k, j))]
private def rectC (n : ℕ) : Circuit (Input n) (S n) :=
  .seq (conjC n) <| .seq (entC n) <|
    .seq (.batch (ι := Fin n × Fin n) inferInstance (subS n)) <|
    .seq (.wire fun ((l, r), j) => ((l, j), r)) (.batch (ι := Fin n × M n) inferInstance (subS n))

private def pos {n : ℕ} (s : M n) : Bool := (univ.filter fun i => s i = false).card % 2 == 0
private noncomputable def sgn {n : ℕ} (s : M n) : ℂ := if pos s then 1 else -1

private def mL : (n : ℕ) → List (M n)
  | 0 => [Fin.elim0]
  | n + 1 => (mL n).map (Fin.cons false) ++ (mL n).map (Fin.cons true)

private lemma mL_mem (n : ℕ) (s : M n) : s ∈ mL n := by
  induction n with
  | zero => simp [mL, Subsingleton.elim s Fin.elim0]
  | succ n ih =>
    have h := Fin.cons_self_tail s; simp only [mL, List.mem_append, List.mem_map]
    cases hb : s 0
    · exact Or.inl ⟨Fin.tail s, ih _, hb ▸ h⟩
    · exact Or.inr ⟨Fin.tail s, ih _, hb ▸ h⟩

private lemma mL_nd (n : ℕ) : (mL n).Nodup := by
  induction n with
  | zero => simp [mL]
  | succ n ih =>
    have hi (b : Bool) : Function.Injective (Fin.cons (α := fun _ : Fin (n + 1) => Bool) b) :=
      fun _ _ h => by simpa using congrArg Fin.tail h
    refine List.Nodup.append (ih.map (hi false)) (ih.map (hi true)) fun s hs hr => ?_
    obtain ⟨_, _, hu⟩ := List.mem_map.mp hs; obtain ⟨_, _, hv⟩ := List.mem_map.mp hr
    have := congrFun (hu.trans hv.symm) 0; simp at this

private def bL (n : ℕ) : List (B n) := (mL n).product (mL n)
private def bF (n : ℕ) : Finset (B n) := ⟨bL n, (mL_nd n).product (mL_nd n)⟩
private lemma bF_univ (n : ℕ) : bF n = univ := by
  ext ⟨s, r⟩; change (s, r) ∈ bL n ↔ (s, r) ∈ (univ : Finset (B n)); simp [bL, mL_mem]

private def prodC (n : ℕ) : Circuit (S n) (B n) :=
  .stage inferInstance fun (s, r) => .prod ((List.finRange n).map fun l => ((l, r), s))
private def sgnC (n : ℕ) : Circuit (B n) (B n) :=
  .stage inferInstance fun (s, r) => if pos s == pos r then .copy (s, r) else .neg (s, r)
private def totC (n : ℕ) : Circuit (B n) Unit := .stage inferInstance fun _ => .sum (bL n)
private def alg (n : ℕ) : Circuit (Input n) Unit :=
  .seq (rectC n) <| .seq (prodC n) <| .seq (sgnC n) (totC n)

private noncomputable def wt {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ) (j k l : Fin n) : ℂ :=
  A j l * star (A k l) * T k j
private noncomputable def rst {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) (s r : M n) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, if s j && r k then wt A T j k l else 0

private lemma alg_ev {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ) :
    (alg n).eval (inputs A T) () = tensorPermanent A T := by
  classical
  have rEv (l : Fin n) (s r : M n) : (rectC n).eval (inputs A T) ((l, r), s) = rst A T l s r := by
    simp only [rectC, Circuit.eval, subEv, rst]
    refine sum_congr rfl fun j _ => ?_
    cases s j
    · simp
    · simp only [Bool.true_and, if_true]
      exact sum_congr rfl fun k _ => by simp [entC, conjC, Circuit.eval, Gate.eval, inputs, wt, mul_assoc]
  have pFr (f : Fin n → ℂ) : ((List.finRange n).map f).prod = ∏ l, f l := by
    change (⟨List.finRange n, List.nodup_finRange n⟩ : Finset (Fin n)).prod f = _; rw [← Fin.univ_def]
  have sBl (f : B n → ℂ) : ((bL n).map f).sum = ∑ sr, f sr := by change (bF n).sum f = _; rw [bF_univ]
  have hEv : (alg n).eval (inputs A T) () = ∑ sr : B n, (sgn sr.1 * sgn sr.2) * ∏ l, rst A T l sr.1 sr.2 := by
    simp only [alg, Circuit.eval, totC, Gate.eval, sBl]
    refine sum_congr rfl fun ⟨s, r⟩ _ => ?_
    simp only [sgnC, prodC, Circuit.eval, Gate.eval, List.map_map, Function.comp_def, rEv, pFr]
    cases hs : pos s <;> cases hr : pos r <;> simp [hs, hr, Gate.eval, sgn]
  have hSgn (s : M n) : sgn s = ∏ i : Fin n, if s i = false then (-1 : ℂ) else 1 := by
    rw [← prod_filter, prod_const]; unfold sgn pos; simp only [beq_iff_eq]
    split_ifs with h
    · exact (Even.neg_one_pow (α := ℂ) (Nat.even_iff.mpr h)).symm
    · exact (Odd.neg_one_pow (α := ℂ) (Nat.odd_iff.mpr (by omega))).symm
  let cov (s : M n) (f : Fin n → Fin n) : Prop := ∀ l, s (f l) = true
  have hCov (f : Fin n → Fin n) : (∑ s : M n, sgn s * if cov s f then (1 : ℂ) else 0) = if Function.Surjective f then 1 else 0 := by
    let cd (j : Fin n) := ∃ l, f l = j
    let lw (j : Fin n) (b : Bool) : ℂ := (if b = false then -1 else 1) * (if cd j → b = true then 1 else 0)
    have h1 : (∑ s : M n, sgn s * if cov s f then (1 : ℂ) else 0) = ∑ s : M n, ∏ j, lw j (s j) :=
      sum_congr rfl fun s _ => by
        have hc : cov s f ↔ ∀ j, cd j → s j = true := ⟨fun h _ ⟨l, hl⟩ => hl ▸ h l, fun h l => h (f l) (show cd (f l) from ⟨l, rfl⟩)⟩
        rw [hSgn, if_congr hc rfl rfl, ← show (∏ j : Fin n, if cd j → s j = true then (1 : ℂ) else 0) =
            if ∀ j, cd j → s j = true then 1 else 0 by rw [Fintype.prod_ite_zero]; simp, ← prod_mul_distrib]
    have h2 : (∏ j : Fin n, ∑ b : Bool, lw j b) = ∏ j : Fin n, if cd j then (1 : ℂ) else 0 :=
      prod_congr rfl fun j _ => by by_cases hj : cd j <;> simp [lw, hj]
    rw [h1, ← Fintype.prod_sum lw, h2, Fintype.prod_ite_zero]
    by_cases hf : Function.Surjective f
    · have hh : ∀ j, cd j := hf; simp [hf, hh]
    · have hh : ¬∀ j, cd j := hf; simp [hf, hh]
  have hTm (s r : M n) : (∏ l, rst A T l s r) = ∑ f : Fin n → Entry n,
      if cov s (fun l => (f l).1) ∧ cov r (fun l => (f l).2) then ∏ l, wt A T (f l).1 (f l).2 l else 0 := by
    simp only [rst, ← Fintype.sum_prod_type']; rw [Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_; rw [Fintype.prod_ite_zero]; congr 1; simp only [Bool.and_eq_true, forall_and, cov]
  have hSP (g : (Fin n → Fin n) → ℂ) : (∑ f : Fin n → Fin n, if Function.Surjective f then g f else 0) = ∑ e : Equiv.Perm (Fin n), g e := by
    rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ]
    exact Fintype.sum_equiv ⟨fun f : {f : Fin n → Fin n // Function.Surjective f} => Equiv.ofBijective f.1 ⟨Finite.injective_iff_surjective.mpr f.2, f.2⟩,
      fun p => ⟨p, p.surjective⟩, fun _ => rfl, fun _ => Equiv.ext fun _ => rfl⟩ (fun f => g f.1) (fun p => g p) fun _ => rfl
  rw [hEv]; simp_rw [hTm, mul_sum]; rw [sum_comm]
  have h2 : (∑ f : Fin n → Entry n, ∑ sr : B n, (sgn sr.1 * sgn sr.2) *
      if cov sr.1 (fun l => (f l).1) ∧ cov sr.2 (fun l => (f l).2) then ∏ l, wt A T (f l).1 (f l).2 l else 0) =
      ∑ f : Fin n → Entry n, if Function.Surjective (fun l => (f l).1) ∧ Function.Surjective (fun l => (f l).2)
      then ∏ l, wt A T (f l).1 (f l).2 l else 0 := by
    refine sum_congr rfl fun f _ => ?_
    let w := ∏ l, wt A T (f l).1 (f l).2 l
    let a1 (s : M n) := sgn s * if cov s (fun l => (f l).1) then (1 : ℂ) else 0
    let a2 (r : M n) := sgn r * if cov r (fun l => (f l).2) then (1 : ℂ) else 0
    calc _ = ∑ sr : B n, (a1 sr.1 * a2 sr.2) * w := sum_congr rfl fun sr _ => by dsimp [a1, a2, w]; split_ifs <;> simp_all
      _ = ((∑ s, a1 s) * ∑ r, a2 r) * w := by simp only [← sum_mul, Fintype.sum_prod_type, ← mul_sum]
      _ = _ := by
        dsimp [a1, a2]; rw [hCov, hCov]
        by_cases hs : Function.Surjective (fun l => (f l).1) <;> by_cases hr : Function.Surjective (fun l => (f l).2) <;> simp [hs, hr, w]
  rw [h2]
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin n) (fun _ => Fin n)
  have h3 : (∑ f : Fin n → Entry n, if Function.Surjective (fun l => (f l).1) ∧ Function.Surjective (fun l => (f l).2)
      then ∏ l, wt A T (f l).1 (f l).2 l else 0) =
      ∑ f : Equiv.Perm (Fin n), ∑ g : Equiv.Perm (Fin n), ∏ l, wt A T (f l) (g l) l := by
    have h3a : (∑ fg : (Fin n → Fin n) × (Fin n → Fin n), if Function.Surjective fg.1 ∧ Function.Surjective fg.2
        then ∏ l, wt A T (fg.1 l) (fg.2 l) l else 0) =
        ∑ f : Fin n → Fin n, if Function.Surjective f then ∑ g : Fin n → Fin n, if Function.Surjective g then ∏ l, wt A T (f l) (g l) l else 0 else 0 := by
      rw [Fintype.sum_prod_type]; exact sum_congr rfl fun f _ => by by_cases hf : Function.Surjective f <;> simp [hf]
    rw [Fintype.sum_equiv e (fun f => if Function.Surjective (fun l => (f l).1) ∧ Function.Surjective (fun l => (f l).2)
        then ∏ l, wt A T (f l).1 (f l).2 l else 0)
      (fun fg => if Function.Surjective fg.1 ∧ Function.Surjective fg.2
        then ∏ l, wt A T (fg.1 l) (fg.2 l) l else 0) fun _ => rfl, h3a]
    simp_rw [hSP]
  rw [h3]; unfold tensorPermanent; conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun f => ?_
  refine Fintype.sum_equiv ⟨fun g => f.symm.trans g, fun s => f.trans s, fun _ => Equiv.ext fun _ => by simp,
    fun _ => Equiv.ext fun _ => by simp⟩ _ _ fun g => ?_
  exact Fintype.prod_equiv f _ _ fun l => by simp [wt]

private lemma alg_cost (n : ℕ) : (alg n).cost ≤ 16 * (n + 1) * 4 ^ n := by
  have hp2 : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; rfl
  have hc : (conjC n).cost ≤ 3 * n ^ 2 := by
    change (∑ i : Input n ⊕ Entry n, (Sum.elim Gate.copy (fun ij : Entry n => Gate.conj (Sum.inl ij : Input n)) i).cost) ≤ _
    rw [Fintype.sum_sum_type]; simp [Gate.cost, Entry, pow_two]; omega
  have he : (entC n).cost ≤ 3 * n ^ 3 := by
    unfold entC
    refine (stLe _ 3 fun _ => le_rfl).trans_eq ?_
    simp [Fintype.card_prod]; ring
  have h1 : Fintype.card (Fin n × Fin n) * (subS n).cost ≤ 2 * n ^ 2 * 2 ^ n := by
    convert Nat.mul_le_mul_left (Fintype.card (Fin n × Fin n)) (subC n) using 1
    simp [Fintype.card_prod, pow_two]; ring
  have h2 : Fintype.card (Fin n × M n) * (subS n).cost ≤ 2 * n * 4 ^ n := by
    convert Nat.mul_le_mul_left (Fintype.card (Fin n × M n)) (subC n) using 1
    rw [Fintype.card_prod, cM, Fintype.card_fin, ← hp2]; ring
  have hr : (rectC n).cost ≤ 3 * n ^ 2 + 3 * n ^ 3 + 2 * n ^ 2 * 2 ^ n + 2 * n * 4 ^ n := by
    simp only [rectC, Circuit.cost, zero_add]
    change (conjC n).cost + ((entC n).cost + (Fintype.card (Fin n × Fin n) * (subS n).cost + Fintype.card (Fin n × M n) * (subS n).cost)) ≤ _
    omega
  have hp : (prodC n).cost ≤ 4 ^ n * n := by
    unfold prodC; rw [← cB]
    exact stLe (fun ((s, r) : B n) => Gate.prod ((List.finRange n).map fun l => ((l, r), s))) n fun _ => by simp [Gate.cost]
  have hs : (sgnC n).cost ≤ 4 ^ n := by
    unfold sgnC; rw [← cB, ← Nat.mul_one (Fintype.card (B n))]
    exact stLe (fun ((s, r) : B n) => if pos s == pos r then Gate.copy (s, r) else Gate.neg (s, r)) 1
      fun ⟨s, r⟩ => by by_cases h : pos s = pos r <;> simp [h, Gate.cost]
  have ht : (totC n).cost = 4 ^ n := by
    change (∑ _ : Unit, (bL n).length) = _; simp only [Fintype.sum_unique]
    change (bF n).card = _; rw [bF_univ, card_univ, cB]
  have hd : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  have hq : n ^ 2 ≤ 4 ^ n := by rw [pow_two, ← hp2]; exact Nat.mul_le_mul hd hd
  have hcb : n ^ 3 ≤ n * 4 ^ n := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left n hq
  have hcr : n ^ 2 * 2 ^ n ≤ n * 4 ^ n := by rw [pow_two, mul_assoc, ← hp2]; exact Nat.mul_le_mul_left n (Nat.mul_le_mul_right (2 ^ n) hd)
  simp only [alg, Circuit.cost]
  calc _ ≤ 3 * n ^ 2 + 3 * n ^ 3 + 2 * (n ^ 2 * 2 ^ n) + 2 * n * 4 ^ n + 4 ^ n * n + 4 ^ n + 4 ^ n := by rw [← mul_assoc]; omega
    _ ≤ 3 * 4 ^ n + 3 * (n * 4 ^ n) + 2 * (n * 4 ^ n) + 2 * n * 4 ^ n + 4 ^ n * n + 4 ^ n + 4 ^ n := by gcongr
    _ = (8 * n + 5) * 4 ^ n := by ring
    _ ≤ _ := by gcongr; omega

end OMA.S_mo_179443

open OMA.S_mo_179443 in
theorem OMA.solution : type_of% @OMA.S_mo_179443.main :=
  ⟨alg, fun _ A T _ _ => alg_ev A T, fun m => ⟨32 * m + 1, fun n hn => by
    have h1 : n + 1 ≤ 2 * n := by omega
    have h2 : 32 * m ≤ n := by omega
    calc _ ≤ m * (16 * (n + 1) * 4 ^ n) := Nat.mul_le_mul_left _ (alg_cost n)
      _ ≤ m * (16 * (2 * n) * 4 ^ n) := by gcongr
      _ = (32 * m) * n * 4 ^ n := by ring
      _ ≤ n ^ 2 * 4 ^ n := by rw [pow_two]; gcongr⟩⟩
