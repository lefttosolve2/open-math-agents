import OMAStatements.S_mo_247925

/-!
# Proof of the Stöhr–Voloch Formula for the Cartier–Manin Matrix (MO 247925)

Purely constructive, zero-axiom (`[]`) proof of `OMA.S_mo_247925.main`:
1. Genus & regular basis combinatorics (`regIdxList_nodup`, `regIdxList_spec`,
   `regIdxList_length`).
2. Bivariate polynomial degree bounds (`hasDeg_polyMul`, `hasDeg_polyPow`,
   `hasDeg_nabla_of_deg`) and monomial Cauchy product (`polyMul_monomial`).
3. Block-sum collapse for the two-variable Cartier operator (`cartier2_polyForm2`).
4. Stöhr–Voloch formula via `divF_eq_divFP`, `cartier2_divFP`, and `resF_cartier2`.
5. Commutative-monoid list re-indexing (`listSum_eq_of_nodup`) yielding Manin's
   explicit Cartier–Manin matrix identity.
-/

namespace OMA.S_mo_247925

section FieldAndPoly

variable (K : PerfectCharPField)

private theorem k_add_zero (a : K.El) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem k_add_cancel_left {a b c : K.El} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem k_mul_zero (a : K.El) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, k_add_zero]
  exact k_add_cancel_left K h

private theorem k_zero_mul (a : K.El) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private theorem k_mul_one (a : K.El) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem k_frobInv_zero : K.frobInv K.zero = K.zero := by
  have h := congrArg K.frobInv K.frob_zero
  rw [K.frobInv_frob] at h
  exact h.symm

private theorem kFinSum_congr :
    ∀ {n : Nat} {f g : Fin n → K.El}, (∀ i, f i = g i) → kFinSum K f = kFinSum K g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    show K.add (kFinSum K (fun i => f i.castSucc)) (f (Fin.last _)) =
      K.add (kFinSum K (fun i => g i.castSucc)) (g (Fin.last _))
    rw [kFinSum_congr (fun i => h i.castSucc), h (Fin.last _)]

private theorem kFinSum_zero : ∀ (n : Nat), kFinSum K (fun _ : Fin n => K.zero) = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (kFinSum K (fun _ : Fin n => K.zero)) K.zero = K.zero
    rw [kFinSum_zero n, K.zero_add]

private theorem kFinSum_ite_eq :
    ∀ {n : Nat} (j : Fin n) (f : Fin n → K.El),
      kFinSum K (fun i => if i = j then f i else K.zero) = f j
  | 0, j, _ => j.elim0
  | n + 1, j, f => by
    refine Fin.lastCases ?_ ?_ j
    · show K.add (kFinSum K (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else K.zero))
          (if Fin.last n = Fin.last n then f (Fin.last n) else K.zero) = f (Fin.last n)
      have h0 : kFinSum K (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else K.zero) = K.zero := by
        refine (kFinSum_congr K fun i => ?_).trans (kFinSum_zero K n)
        exact if_neg (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))
      rw [h0, K.zero_add, if_pos rfl]
    · intro j'
      show K.add (kFinSum K (fun i : Fin n => if i.castSucc = j'.castSucc then f i.castSucc else K.zero))
          (if Fin.last n = j'.castSucc then f (Fin.last n) else K.zero) = f j'.castSucc
      have hlast : (if Fin.last n = j'.castSucc then f (Fin.last n) else K.zero) = K.zero :=
        if_neg (fun h => Nat.ne_of_lt j'.isLt (congrArg Fin.val h.symm))
      have hleft : kFinSum K (fun i : Fin n => if i.castSucc = j'.castSucc then f i.castSucc else K.zero) =
          kFinSum K (fun i : Fin n => if i = j' then f i.castSucc else K.zero) := by
        apply kFinSum_congr K
        intro i
        by_cases hij : i = j'
        · rw [if_pos (congrArg Fin.castSucc hij), if_pos hij]
        · rw [if_neg (fun h => hij (Fin.castSucc_inj.mp h)), if_neg hij]
      rw [hlast, k_add_zero, hleft, kFinSum_ite_eq j' (fun i => f i.castSucc)]

private theorem hasDeg_mono {P : Poly2 K} {D1 D2 : Nat} (hD : HasDeg K P D1) (hle : D1 ≤ D2) :
    HasDeg K P D2 := fun u v huv => hD u v (Nat.lt_of_le_of_lt hle huv)

private theorem hasDeg_polyOne : HasDeg K (polyOne K) 0 := by
  intro u v huv
  show (if u = 0 ∧ v = 0 then K.one else K.zero) = K.zero
  have hne : ¬ (u = 0 ∧ v = 0) := by omega
  exact if_neg hne

private theorem hasDeg_polyMonomial (r s : Nat) : HasDeg K (polyMonomial K r s) (r + s) := by
  intro u v huv
  show (if u = r ∧ v = s then K.one else K.zero) = K.zero
  have hne : ¬ (u = r ∧ v = s) := by omega
  exact if_neg hne

private theorem hasDeg_polyMul {P Q : Poly2 K} {D1 D2 : Nat}
    (hP : HasDeg K P D1) (hQ : HasDeg K Q D2) : HasDeg K (polyMul K P Q) (D1 + D2) := by
  intro u v huv
  show kFinSum K (fun a : Fin (u + 1) =>
      kFinSum K (fun b : Fin (v + 1) => K.mul (P a.val b.val) (Q (u - a.val) (v - b.val)))) = K.zero
  refine (kFinSum_congr K fun a => ?_).trans (kFinSum_zero K (u + 1))
  refine (kFinSum_congr K fun b => ?_).trans (kFinSum_zero K (v + 1))
  by_cases hab : D1 < a.val + b.val
  · rw [hP a.val b.val hab, k_zero_mul]
  · have h2 : D2 < (u - a.val) + (v - b.val) := by
      have ha : a.val ≤ u := Nat.le_of_lt_succ a.isLt
      have hb : b.val ≤ v := Nat.le_of_lt_succ b.isLt
      omega
    rw [hQ (u - a.val) (v - b.val) h2, k_mul_zero]

private theorem hasDeg_polyPow {P : Poly2 K} {D : Nat} (hP : HasDeg K P D) :
    ∀ (k : Nat), HasDeg K (polyPow K P k) (k * D)
  | 0 => by
    show HasDeg K (polyOne K) (0 * D)
    rw [Nat.zero_mul]
    exact hasDeg_polyOne K
  | k + 1 => by
    have h := hasDeg_polyMul K hP (hasDeg_polyPow hP k)
    have heq : D + k * D = (k + 1) * D := by rw [Nat.succ_mul, Nat.add_comm]
    rw [heq] at h
    exact h

private theorem hasDeg_nabla_curve {P : Poly2 K} {d : Nat} (hd : 3 ≤ d)
    (hP : HasDeg K P ((K.p - 1) * d + (d - 3))) :
    HasDeg K (nabla K P) (d - 3) := by
  intro i j hij
  show K.frobInv (P (K.p * (i + 1) - 1) (K.p * (j + 1) - 1)) = K.zero
  have hp := K.hp
  have h1 : 1 ≤ K.p * (i + 1) := by
    have : 1 * 1 ≤ K.p * (i + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2 : 1 ≤ K.p * (j + 1) := by
    have : 1 * 1 ≤ K.p * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hlt : (K.p - 1) * d + (d - 3) < (K.p * (i + 1) - 1) + (K.p * (j + 1) - 1) := by
    have hmul : K.p * d ≤ K.p * (i + j + 2) := Nat.mul_le_mul_left K.p (by omega)
    have hdist : K.p * (i + j + 2) = K.p * (i + 1) + K.p * (j + 1) := by
      rw [← Nat.mul_add]
      exact congrArg (K.p * ·) (by omega)
    have hpd : (K.p - 1) * d + d = K.p * d := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : d ≤ K.p * d := Nat.le_mul_of_pos_left d (by omega)
      omega
    omega
  rw [hP _ _ hlt, k_frobInv_zero]

private theorem polyMul_monomial (P : Poly2 K) (r s u v : Nat) :
    polyMul K P (polyMonomial K r s) u v =
      if r ≤ u ∧ s ≤ v then P (u - r) (v - s) else K.zero := by
  show kFinSum K (fun a : Fin (u + 1) =>
      kFinSum K (fun b : Fin (v + 1) =>
        K.mul (P a.val b.val) (if u - a.val = r ∧ v - b.val = s then K.one else K.zero))) = _
  by_cases hrs : r ≤ u ∧ s ≤ v
  · rw [if_pos hrs]
    let a0 : Fin (u + 1) := ⟨u - r, by omega⟩
    let b0 : Fin (v + 1) := ⟨v - s, by omega⟩
    have houter : kFinSum K (fun a : Fin (u + 1) =>
          kFinSum K (fun b : Fin (v + 1) =>
            K.mul (P a.val b.val) (if u - a.val = r ∧ v - b.val = s then K.one else K.zero))) =
        kFinSum K (fun a : Fin (u + 1) => if a = a0 then P a.val (v - s) else K.zero) := by
      apply kFinSum_congr K
      intro a
      by_cases ha : a = a0
      · rw [if_pos ha]
        have hinner : kFinSum K (fun b : Fin (v + 1) =>
              K.mul (P a.val b.val) (if u - a.val = r ∧ v - b.val = s then K.one else K.zero)) =
            kFinSum K (fun b : Fin (v + 1) => if b = b0 then P a.val b.val else K.zero) := by
          apply kFinSum_congr K
          intro b
          have hua : u - a.val = r := by
            have : a.val = u - r := congrArg Fin.val ha
            omega
          by_cases hb : b = b0
          · have hvb : v - b.val = s := by
              have : b.val = v - s := congrArg Fin.val hb
              omega
            rw [if_pos ⟨hua, hvb⟩, if_pos hb, k_mul_one]
          · have hvb : v - b.val ≠ s := by
              intro hEq
              apply hb
              apply Fin.ext
              have hb' : b.val ≤ v := Nat.le_of_lt_succ b.isLt
              show b.val = v - s
              omega
            rw [if_neg (fun h => hvb h.2), if_neg hb, k_mul_zero]
        rw [hinner, kFinSum_ite_eq K b0]
      · rw [if_neg ha]
        refine (kFinSum_congr K fun b => ?_).trans (kFinSum_zero K (v + 1))
        have hua : u - a.val ≠ r := by
          intro hEq
          apply ha
          apply Fin.ext
          have ha' : a.val ≤ u := Nat.le_of_lt_succ a.isLt
          show a.val = u - r
          omega
        rw [if_neg (fun h => hua h.1), k_mul_zero]
    rw [houter, kFinSum_ite_eq K a0]
  · rw [if_neg hrs]
    refine (kFinSum_congr K fun a => ?_).trans (kFinSum_zero K (u + 1))
    refine (kFinSum_congr K fun b => ?_).trans (kFinSum_zero K (v + 1))
    have hne : ¬ (u - a.val = r ∧ v - b.val = s) := by
      intro ⟨h1, h2⟩
      exact hrs ⟨by omega, by omega⟩
    rw [if_neg hne, k_mul_zero]

private theorem nabla_polyMul_monomial (f : Poly2 K) (r i : Nat × Nat) :
    nabla K (polyMul K (polyPow K f (K.p - 1)) (polyMonomial K r.1 r.2)) i.1 i.2 =
      K.frobInv (cartierManinEntry K f r i) := by
  show K.frobInv (polyMul K (polyPow K f (K.p - 1)) (polyMonomial K r.1 r.2)
      (K.p * (i.1 + 1) - 1) (K.p * (i.2 + 1) - 1)) =
    K.frobInv (if r.1 + 1 ≤ K.p * (i.1 + 1) ∧ r.2 + 1 ≤ K.p * (i.2 + 1) then
      polyPow K f (K.p - 1) (K.p * (i.1 + 1) - (r.1 + 1)) (K.p * (i.2 + 1) - (r.2 + 1))
    else K.zero)
  rw [polyMul_monomial K]
  have hp := K.hp
  have h1 : 1 ≤ K.p * (i.1 + 1) := by
    have : 1 * 1 ≤ K.p * (i.1 + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2 : 1 ≤ K.p * (i.2 + 1) := by
    have : 1 * 1 ≤ K.p * (i.2 + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  by_cases hle : r.1 + 1 ≤ K.p * (i.1 + 1) ∧ r.2 + 1 ≤ K.p * (i.2 + 1)
  · have hle' : r.1 ≤ K.p * (i.1 + 1) - 1 ∧ r.2 ≤ K.p * (i.2 + 1) - 1 := by omega
    rw [if_pos hle', if_pos hle]
    have e1 : K.p * (i.1 + 1) - 1 - r.1 = K.p * (i.1 + 1) - (r.1 + 1) := by omega
    have e2 : K.p * (i.2 + 1) - 1 - r.2 = K.p * (i.2 + 1) - (r.2 + 1) := by omega
    rw [e1, e2]
  · have hle' : ¬ (r.1 ≤ K.p * (i.1 + 1) - 1 ∧ r.2 ≤ K.p * (i.2 + 1) - 1) := by omega
    rw [if_neg hle', if_neg hle]

end FieldAndPoly

section ListAndBasis

private theorem listNoDup_append {α : Type} :
    ∀ {l1 l2 : List α}, ListNoDup l1 → ListNoDup l2 → (∀ x, x ∈ l1 → x ∉ l2) →
      ListNoDup (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: t, l2, ⟨hna, ht⟩, h2, hdisj => by
    refine ⟨fun hmem => ?_, listNoDup_append ht h2 (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    cases List.mem_append.mp hmem with
    | inl h => exact hna h
    | inr h => exact hdisj a (List.Mem.head t) h

private theorem listNoDup_ofFn {α : Type} :
    ∀ {n : Nat} (f : Fin n → α), (∀ i j, f i = f j → i = j) → ListNoDup (List.ofFn f)
  | 0, _, _ => trivial
  | _ + 1, f, hinj => by
    rw [List.ofFn_succ]
    refine ⟨fun hmem => ?_, listNoDup_ofFn (fun i => f i.succ) (fun i j h => Fin.succ_inj.mp (hinj _ _ h))⟩
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    have h0 := hinj j.succ ⟨0, Nat.zero_lt_succ _⟩ hj
    exact Nat.succ_ne_zero j.val (congrArg Fin.val h0)

private theorem regIdxList_spec :
    ∀ (d : Nat) (r : Nat × Nat), r ∈ regIdxList d ↔ r.1 + r.2 + 3 ≤ d
  | 0, r => ⟨(fun h => nomatch h), fun h => by omega⟩
  | 1, r => ⟨(fun h => nomatch h), fun h => by omega⟩
  | 2, r => ⟨(fun h => nomatch h), fun h => by omega⟩
  | d + 3, r => by
    rw [regIdxList, List.mem_append, regIdxList_spec (d + 2) r, List.mem_ofFn]
    constructor
    · intro h
      cases h with
      | inl h1 => omega
      | inr h2 =>
        obtain ⟨i, hi⟩ := h2
        have h1 : i.val = r.1 := congrArg Prod.fst hi
        have h2' : d - i.val = r.2 := congrArg Prod.snd hi
        have hlt : i.val ≤ d := Nat.le_of_lt_succ i.isLt
        omega
    · intro hle
      by_cases hlt : r.1 + r.2 + 3 ≤ d + 2
      · exact Or.inl hlt
      · right
        refine ⟨⟨r.1, by omega⟩, ?_⟩
        exact Prod.ext rfl (show d - r.1 = r.2 by omega)

private theorem regIdxList_nodup : ∀ (d : Nat), ListNoDup (regIdxList d)
  | 0 => trivial
  | 1 => trivial
  | 2 => trivial
  | d + 3 => by
    rw [regIdxList]
    refine listNoDup_append (regIdxList_nodup (d + 2)) ?_ ?_
    · exact listNoDup_ofFn _ (fun i j h => Fin.ext (congrArg Prod.fst h))
    · intro x hx hmem
      have h1 := (regIdxList_spec (d + 2) x).mp hx
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
      have hx1 : i.val = x.1 := congrArg Prod.fst hi
      have hx2 : d - i.val = x.2 := congrArg Prod.snd hi
      have hi' : i.val ≤ d := Nat.le_of_lt_succ i.isLt
      omega

private theorem regIdxList_length : ∀ (d : Nat), (regIdxList d).length = (d - 1) * (d - 2) / 2
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | d + 3 => by
    rw [regIdxList, List.length_append, regIdxList_length (d + 2), List.length_ofFn]
    have h1 : d + 3 - 1 = d + 2 := by omega
    have h2 : d + 3 - 2 = d + 1 := by omega
    have h3 : d + 2 - 1 = d + 1 := by omega
    have h4 : d + 2 - 2 = d := by omega
    rw [h1, h2, h3, h4]
    have hmul : (d + 2) * (d + 1) = (d + 1) * d + 2 * (d + 1) := by
      calc (d + 2) * (d + 1) = (d + 1) * (d + 2) := Nat.mul_comm _ _
        _ = (d + 1) * d + (d + 1) * 2 := Nat.mul_add (d + 1) d 2
        _ = (d + 1) * d + 2 * (d + 1) := by rw [Nat.mul_comm (d + 1) 2]
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

end ListAndBasis

section ListSumAlgebra

private theorem listSum_congr {α M : Type} (z : M) (add : M → M → M)
    {f g : α → M} : ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) →
      listSum z add f l = listSum z add g l
  | [], _ => rfl
  | a :: t, h => by
    show add (f a) (listSum z add f t) = add (g a) (listSum z add g t)
    rw [h a (List.Mem.head t), listSum_congr z add (fun x hx => h x (List.Mem.tail a hx))]

private theorem listSum_zero_of_all {α M : Type} (z : M) (add : M → M → M)
    (hzero_add : ∀ x, add z x = x) {f : α → M} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = z) → listSum z add f l = z
  | [], _ => rfl
  | a :: t, h => by
    show add (f a) (listSum z add f t) = z
    rw [h a (List.Mem.head t), hzero_add, listSum_zero_of_all z add hzero_add (fun x hx => h x (List.Mem.tail a hx))]

private theorem listSum_append {α M : Type} (z : M) (add : M → M → M)
    (hassoc : ∀ x y w, add (add x y) w = add x (add y w))
    (hzero_add : ∀ x, add z x = x) (f : α → M) :
    ∀ (l1 l2 : List α), listSum z add f (l1 ++ l2) = add (listSum z add f l1) (listSum z add f l2)
  | [], l2 => (hzero_add _).symm
  | a :: t, l2 => by
    show add (f a) (listSum z add f (t ++ l2)) = add (add (f a) (listSum z add f t)) (listSum z add f l2)
    rw [listSum_append z add hassoc hzero_add f t l2, hassoc]

private theorem listSum_map {α β M : Type} (z : M) (add : M → M → M)
    (f : β → M) (g : α → β) :
    ∀ (l : List α), listSum z add f (l.map g) = listSum z add (fun x => f (g x)) l
  | [] => rfl
  | a :: t => by
    show add (f (g a)) (listSum z add f (t.map g)) = add (f (g a)) (listSum z add (fun x => f (g x)) t)
    rw [listSum_map z add f g t]

private theorem listSum_flatMap {α β M : Type} (z : M) (add : M → M → M)
    (hassoc : ∀ x y w, add (add x y) w = add x (add y w))
    (hzero_add : ∀ x, add z x = x)
    (f : β → M) (g : α → List β) :
    ∀ (l : List α), listSum z add f (l.flatMap g) = listSum z add (fun a => listSum z add f (g a)) l
  | [] => rfl
  | a :: t => by
    show listSum z add f (g a ++ t.flatMap g) =
      add (listSum z add f (g a)) (listSum z add (fun x => listSum z add f (g x)) t)
    rw [listSum_append z add hassoc hzero_add, listSum_flatMap z add hassoc hzero_add f g t]

private theorem listSum_hom {α M N : Type} (zM : M) (addM : M → M → M)
    (zN : N) (addN : N → N → N) (φ : M → N)
    (h0 : φ zM = zN) (hadd : ∀ x y, φ (addM x y) = addN (φ x) (φ y))
    (f : α → M) : ∀ (l : List α), φ (listSum zM addM f l) = listSum zN addN (fun x => φ (f x)) l
  | [] => h0
  | a :: t => by
    show φ (addM (f a) (listSum zM addM f t)) = addN (φ (f a)) (listSum zN addN (fun x => φ (f x)) t)
    rw [hadd, listSum_hom zM addM zN addN φ h0 hadd f t]

private theorem list_range_add :
    ∀ (a b : Nat), List.range (a + b) = List.range a ++ (List.range b).map (a + ·)
  | a, 0 => by simp
  | a, b + 1 => by
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
      list_range_add a b, List.append_assoc]

/-- Block-sum collapse: summing `F` over `List.range (p * N)` when `F u = z` whenever
`(u + 1) % p ≠ 0` collapses to summing `F (p * (i + 1) - 1)` over `List.range N`. -/
private theorem listSum_range_mul_p {M : Type} (z : M) (add : M → M → M)
    (hassoc : ∀ x y w, add (add x y) w = add x (add y w))
    (hzero_add : ∀ x, add z x = x) (hadd_zero : ∀ x, add x z = x)
    (p : Nat) (hp : 2 ≤ p) (F : Nat → M)
    (hF : ∀ u : Nat, (u + 1) % p ≠ 0 → F u = z) :
    ∀ (N : Nat), listSum z add F (List.range (p * N)) =
      listSum z add (fun i => F (p * (i + 1) - 1)) (List.range N)
  | 0 => rfl
  | N + 1 => by
    rw [Nat.mul_succ, list_range_add, List.range_succ,
      listSum_append z add hassoc hzero_add,
      listSum_append z add hassoc hzero_add,
      listSum_range_mul_p z add hassoc hzero_add hadd_zero p hp F hF N]
    apply congrArg (add _)
    rw [listSum_map z add]
    have hrange : List.range p = List.range (p - 1) ++ [p - 1] := by
      have hp_eq : (p - 1).succ = p := by omega
      rw [← List.range_succ]
      exact congrArg List.range hp_eq.symm
    rw [hrange]
    rw [listSum_append z add hassoc hzero_add]
    have hpre : listSum z add (fun x => F (p * N + x)) (List.range (p - 1)) = z := by
      apply listSum_zero_of_all z add hzero_add
      intro r hr
      have hrlt : r < p - 1 := List.mem_range.mp hr
      apply hF
      have hmod : (p * N + r + 1) % p = r + 1 := by
        have h1 : p * N + r + 1 = (r + 1) + p * N := by omega
        rw [h1, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      omega
    rw [hpre, hzero_add]
    show add (F (p * N + (p - 1))) z = add (F (p * (N + 1) - 1)) z
    have hidx : p * N + (p - 1) = p * (N + 1) - 1 := by
      rw [Nat.mul_succ]
      omega
    rw [hidx]

private theorem list_split_of_mem {α : Type} [DecidableEq α] :
    ∀ {a : α} {l : List α}, a ∈ l → ∃ l1 l2 : List α, l = l1 ++ a :: l2
  | a, [], h => nomatch h
  | a, b :: t, h => by
    by_cases hab : a = b
    · exact ⟨[], t, by rw [hab]; rfl⟩
    · cases h with
      | head => exact False.elim (hab rfl)
      | tail _ ht =>
        obtain ⟨l1, l2, hl⟩ := list_split_of_mem ht
        exact ⟨b :: l1, l2, by rw [hl]; rfl⟩

private theorem listNoDup_remove_mid {α : Type} :
    ∀ {l1 l2 : List α} {a : α}, ListNoDup (l1 ++ a :: l2) →
      a ∉ l1 ∧ a ∉ l2 ∧ ListNoDup (l1 ++ l2)
  | [], l2, a, ⟨hna, h2⟩ => ⟨(fun h => nomatch h), hna, h2⟩
  | b :: t, l2, a, ⟨hnb, htail⟩ => by
    obtain ⟨ha1, ha2, hnd⟩ := listNoDup_remove_mid htail
    have hne : a ≠ b := fun h => hnb (List.mem_append.mpr (Or.inr (h ▸ List.Mem.head l2)))
    refine ⟨fun hm => ?_, ha2, ⟨fun hm => ?_, hnd⟩⟩
    · cases hm with
      | head => exact hne rfl
      | tail _ ht => exact ha1 ht
    · cases List.mem_append.mp hm with
      | inl h => exact hnb (List.mem_append.mpr (Or.inl h))
      | inr h => exact hnb (List.mem_append.mpr (Or.inr (List.Mem.tail a h)))

/-- Commutative-monoid list re-indexing for duplicate-free lists with equal nonzero support. -/
private theorem listSum_eq_of_nodup {α M : Type} [DecidableEq α]
    (z : M) (add : M → M → M)
    (hassoc : ∀ x y w, add (add x y) w = add x (add y w))
    (hcomm : ∀ x y, add x y = add y x)
    (hzero_add : ∀ x, add z x = x)
    (F : α → M) :
    ∀ (l1 l2 : List α), ListNoDup l1 → ListNoDup l2 →
      (∀ x, x ∈ l1 → x ∉ l2 → F x = z) →
      (∀ x, x ∈ l2 → x ∉ l1 → F x = z) →
      listSum z add F l1 = listSum z add F l2
  | [], l2, _, _, _, h2 => (listSum_zero_of_all z add hzero_add (fun x hx => h2 x hx (fun h => nomatch h))).symm
  | a :: t, l2, ⟨hna, ht⟩, hl2, h1, h2 => by
    by_cases ham : a ∈ l2
    · obtain ⟨p1, p2, hp⟩ := list_split_of_mem ham
      rw [hp] at hl2 h1 h2 ⊢
      obtain ⟨hap1, hap2, hnd'⟩ := listNoDup_remove_mid hl2
      have hih : listSum z add F t = listSum z add F (p1 ++ p2) := by
        apply listSum_eq_of_nodup z add hassoc hcomm hzero_add F t (p1 ++ p2) ht hnd'
        · intro x hxt hxnot
          apply h1 x (List.Mem.tail a hxt)
          intro hmem
          cases List.mem_append.mp hmem with
          | inl h => exact hxnot (List.mem_append.mpr (Or.inl h))
          | inr h =>
            cases h with
            | head => exact hna hxt
            | tail _ h' => exact hxnot (List.mem_append.mpr (Or.inr h'))
        · intro x hxp hxnot
          apply h2 x
          · cases List.mem_append.mp hxp with
            | inl h => exact List.mem_append.mpr (Or.inl h)
            | inr h => exact List.mem_append.mpr (Or.inr (List.Mem.tail a h))
          · intro hmem
            cases hmem with
            | head =>
              cases List.mem_append.mp hxp with
              | inl h => exact hap1 h
              | inr h => exact hap2 h
            | tail _ h' => exact hxnot h'
      show add (F a) (listSum z add F t) = listSum z add F (p1 ++ a :: p2)
      rw [hih, listSum_append z add hassoc hzero_add, listSum_append z add hassoc hzero_add]
      show add (F a) (add (listSum z add F p1) (listSum z add F p2)) =
        add (listSum z add F p1) (add (F a) (listSum z add F p2))
      rw [← hassoc, hcomm (F a) (listSum z add F p1), hassoc]
    · have hFa : F a = z := h1 a (List.Mem.head t) ham
      show add (F a) (listSum z add F t) = listSum z add F l2
      rw [hFa, hzero_add]
      apply listSum_eq_of_nodup z add hassoc hcomm hzero_add F t l2 ht hl2
      · intro x hxt hxnot
        exact h1 x (List.Mem.tail a hxt) hxnot
      · intro x hxl2 hxnot
        apply h2 x hxl2
        intro hmem
        cases hmem with
        | head => exact ham hxl2
        | tail _ h' => exact hxnot h'

private theorem listNoDup_prod_range (D : Nat) :
    ListNoDup ((List.range (D + 1)).flatMap (fun u => (List.range (D + 1)).map (fun v => (u, v)))) := by
  have hgen : ∀ (l1 l2 : List Nat), ListNoDup l1 → ListNoDup l2 →
      ListNoDup (l1.flatMap (fun u => l2.map (fun v => (u, v)))) := by
    intro l1 l2 hl1 hl2
    induction l1 with
    | nil => trivial
    | cons a t ih =>
      obtain ⟨hna, ht⟩ := hl1
      show ListNoDup (l2.map (fun v => (a, v)) ++ t.flatMap (fun u => l2.map (fun v => (u, v))))
      refine listNoDup_append ?_ (ih ht) ?_
      · clear ih hna ht
        induction l2 with
        | nil => trivial
        | cons b s ih2 =>
          obtain ⟨hnb, hs⟩ := hl2
          refine ⟨fun hm => ?_, ih2 hs⟩
          obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
          have hbv : v = b := congrArg Prod.snd heq
          exact hnb (hbv ▸ hv)
      · intro x hx hmem
        obtain ⟨v, _, hvx⟩ := List.mem_map.mp hx
        obtain ⟨u, hu, hux⟩ := List.mem_flatMap.mp hmem
        obtain ⟨w, _, hwx⟩ := List.mem_map.mp hux
        have hau : a = u := (congrArg Prod.fst hvx).trans (congrArg Prod.fst hwx).symm
        exact hna (hau ▸ hu)
  have hnd_range : ∀ n : Nat, ListNoDup (List.range n) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.range_succ]
      refine listNoDup_append ih ⟨(fun h => nomatch h), trivial⟩ ?_
      intro x hx hm
      have hlt : x < n := List.mem_range.mp hx
      cases hm with
      | head => exact Nat.lt_irrefl n hlt
      | tail _ h => exact nomatch h
  exact hgen _ _ (hnd_range (D + 1)) (hnd_range (D + 1))

end ListSumAlgebra

section StohrVoloch

/-- Two-variable Cartier operator on polynomial 2-forms equals `∇`. -/
private theorem cartier2_polyForm2 {K : PerfectCharPField} {d : Nat}
    (C : PlaneCurveCartier K d) (g : Poly2 K) (D : Nat) (hg : HasDeg K g D) :
    C.cartier2 (C.polyForm2 g) = C.polyForm2 (nabla K g) := by
  have hp := K.hp
  have hD_le : D ≤ K.p * (D + 1) - 1 := by
    have : 2 * (D + 1) ≤ K.p * (D + 1) := Nat.mul_le_mul_right (D + 1) hp
    omega
  have hg_big : HasDeg K g (K.p * (D + 1) - 1) := hasDeg_mono K hg hD_le
  have hlen : K.p * (D + 1) - 1 + 1 = K.p * (D + 1) := by
    have : 2 * (D + 1) ≤ K.p * (D + 1) := Nat.mul_le_mul_right (D + 1) hp
    omega
  have hexp := C.polyForm2_expand g (K.p * (D + 1) - 1) hg_big
  rw [hlen] at hexp
  rw [hexp]
  rw [listSum_hom C.f2Zero C.f2Add C.f2Zero C.f2Add C.cartier2 C.cartier2_zero C.cartier2_add]
  have hinner : ∀ u : Nat,
      C.cartier2 (listSum C.f2Zero C.f2Add
        (fun v => C.f2Smul (g u v) (C.polyForm2 (polyMonomial K u v))) (List.range (K.p * (D + 1)))) =
      listSum C.f2Zero C.f2Add
        (fun v => C.f2Smul (K.frobInv (g u v)) (C.cartier2 (C.polyForm2 (polyMonomial K u v))))
        (List.range (K.p * (D + 1))) := by
    intro u
    rw [listSum_hom C.f2Zero C.f2Add C.f2Zero C.f2Add C.cartier2 C.cartier2_zero C.cartier2_add]
    exact listSum_congr C.f2Zero C.f2Add (fun v _ => C.cartier2_smul (g u v) _)
  rw [listSum_congr C.f2Zero C.f2Add (fun u _ => hinner u)]
  have houter_zero : ∀ u : Nat, (u + 1) % K.p ≠ 0 →
      listSum C.f2Zero C.f2Add
        (fun v => C.f2Smul (K.frobInv (g u v)) (C.cartier2 (C.polyForm2 (polyMonomial K u v))))
        (List.range (K.p * (D + 1))) = C.f2Zero := by
    intro u hu
    apply listSum_zero_of_all C.f2Zero C.f2Add C.f2Zero_add
    intro v _
    rw [C.cartier2_monomial, if_neg (fun h => hu h.1), C.f2Smul_zero_vec]
  rw [listSum_range_mul_p C.f2Zero C.f2Add C.f2Add_assoc C.f2Zero_add C.f2Add_zero K.p hp _ houter_zero (D + 1)]
  have hnabla_deg : HasDeg K (nabla K g) D := by
    intro i j hij
    show K.frobInv (g (K.p * (i + 1) - 1) (K.p * (j + 1) - 1)) = K.zero
    have h1 : 2 * (i + 1) ≤ K.p * (i + 1) := Nat.mul_le_mul_right (i + 1) hp
    have h2 : 2 * (j + 1) ≤ K.p * (j + 1) := Nat.mul_le_mul_right (j + 1) hp
    rw [hg _ _ (by omega), k_frobInv_zero]
  rw [C.polyForm2_expand (nabla K g) D hnabla_deg]
  apply listSum_congr C.f2Zero C.f2Add
  intro i _
  have hinner_zero : ∀ v : Nat, (v + 1) % K.p ≠ 0 →
      C.f2Smul (K.frobInv (g (K.p * (i + 1) - 1) v))
        (C.cartier2 (C.polyForm2 (polyMonomial K (K.p * (i + 1) - 1) v))) = C.f2Zero := by
    intro v hv
    rw [C.cartier2_monomial, if_neg (fun h => hv h.2), C.f2Smul_zero_vec]
  rw [listSum_range_mul_p C.f2Zero C.f2Add C.f2Add_assoc C.f2Zero_add C.f2Add_zero K.p hp _ hinner_zero (D + 1)]
  apply listSum_congr C.f2Zero C.f2Add
  intro j _
  rw [C.cartier2_monomial]
  have hi1 : K.p * (i + 1) - 1 + 1 = K.p * (i + 1) := by
    have : 2 * (i + 1) ≤ K.p * (i + 1) := Nat.mul_le_mul_right (i + 1) hp
    omega
  have hj1 : K.p * (j + 1) - 1 + 1 = K.p * (j + 1) := by
    have : 2 * (j + 1) ≤ K.p * (j + 1) := Nat.mul_le_mul_right (j + 1) hp
    omega
  have hmod1 : (K.p * (i + 1) - 1 + 1) % K.p = 0 := by rw [hi1, Nat.mul_mod_right]
  have hmod2 : (K.p * (j + 1) - 1 + 1) % K.p = 0 := by rw [hj1, Nat.mul_mod_right]
  rw [if_pos ⟨hmod1, hmod2⟩, hi1, hj1, Nat.mul_div_cancel_left (i + 1) (by omega),
    Nat.mul_div_cancel_left (j + 1) (by omega)]
  rfl

/-- Stöhr–Voloch formula and preservation of `Ω⁰(C)`. -/
private theorem stohr_voloch {K : PerfectCharPField} {d : Nat} (hd : 3 ≤ d)
    (C : PlaneCurveCartier K d) (h : Poly2 K) (hh : HasDeg K h (d - 3)) :
    HasDeg K (nabla K (polyMul K (polyPow K C.f (K.p - 1)) h)) (d - 3) ∧
    C.cartier (C.resF (C.divF h)) =
      C.resF (C.divF (nabla K (polyMul K (polyPow K C.f (K.p - 1)) h))) := by
  have hg_deg : HasDeg K (polyMul K (polyPow K C.f (K.p - 1)) h) ((K.p - 1) * d + (d - 3)) :=
    hasDeg_polyMul K (hasDeg_polyPow K C.f_deg (K.p - 1)) hh
  refine ⟨hasDeg_nabla_curve K hd hg_deg, ?_⟩
  rw [← C.resF_cartier2, C.divF_eq_divFP h]
  have hc2 := C.cartier2_divFP _ _ (cartier2_polyForm2 C _ _ hg_deg)
  rw [hc2]

/-- Explicit Cartier–Manin matrix action on every canonical basis differential. -/
private theorem cartier_manin_basis {K : PerfectCharPField} {d : Nat} (hd : 3 ≤ d)
    (C : PlaneCurveCartier K d) (r : Nat × Nat) (hr : r ∈ regIdxList d) :
    C.cartier (C.resF (C.divF (polyMonomial K r.1 r.2))) =
      listSum C.dZero C.dAdd
        (fun i => C.dSmul (K.frobInv (cartierManinEntry K C.f r i))
          (C.resF (C.divF (polyMonomial K i.1 i.2))))
        (regIdxList d) := by
  have hr_deg : r.1 + r.2 ≤ d - 3 := by
    have := (regIdxList_spec d r).mp hr
    omega
  have hmon_deg : HasDeg K (polyMonomial K r.1 r.2) (d - 3) :=
    hasDeg_mono K (hasDeg_polyMonomial K r.1 r.2) hr_deg
  obtain ⟨hP_deg, hSV⟩ := stohr_voloch hd C (polyMonomial K r.1 r.2) hmon_deg
  let P := nabla K (polyMul K (polyPow K C.f (K.p - 1)) (polyMonomial K r.1 r.2))
  rw [hSV, C.divF_expand P (d - 3) hP_deg]
  rw [listSum_hom C.f2Zero C.f2Add C.dZero C.dAdd C.resF C.resF_zero C.resF_add]
  have hinner : ∀ u : Nat,
      C.resF (listSum C.f2Zero C.f2Add
        (fun v => C.f2Smul (P u v) (C.divF (polyMonomial K u v))) (List.range (d - 3 + 1))) =
      listSum C.dZero C.dAdd
        (fun v => C.dSmul (P u v) (C.resF (C.divF (polyMonomial K u v)))) (List.range (d - 3 + 1)) := by
    intro u
    rw [listSum_hom C.f2Zero C.f2Add C.dZero C.dAdd C.resF C.resF_zero C.resF_add]
    exact listSum_congr C.dZero C.dAdd (fun v _ => C.resF_smul (P u v) _)
  rw [listSum_congr C.dZero C.dAdd (fun u _ => hinner u)]
  let F : Nat × Nat → C.Diff := fun i => C.dSmul (P i.1 i.2) (C.resF (C.divF (polyMonomial K i.1 i.2)))
  let prodList := (List.range (d - 3 + 1)).flatMap (fun u => (List.range (d - 3 + 1)).map (fun v => (u, v)))
  have hflat : listSum C.dZero C.dAdd
        (fun u => listSum C.dZero C.dAdd (fun v => F (u, v)) (List.range (d - 3 + 1)))
        (List.range (d - 3 + 1)) =
      listSum C.dZero C.dAdd F prodList := by
    rw [listSum_flatMap C.dZero C.dAdd C.dAdd_assoc C.dZero_add]
    apply listSum_congr C.dZero C.dAdd
    intro u _
    exact (listSum_map C.dZero C.dAdd F (fun v => (u, v)) (List.range (d - 3 + 1))).symm
  rw [hflat]
  have hreindex : listSum C.dZero C.dAdd F prodList = listSum C.dZero C.dAdd F (regIdxList d) := by
    apply listSum_eq_of_nodup C.dZero C.dAdd C.dAdd_assoc C.dAdd_comm C.dZero_add F
      prodList (regIdxList d) (listNoDup_prod_range (d - 3)) (regIdxList_nodup d)
    · intro x _ hxnot
      have hgt : d - 3 < x.1 + x.2 := by
        have hnot : ¬ (x.1 + x.2 + 3 ≤ d) := fun h => hxnot ((regIdxList_spec d x).mpr h)
        omega
      have hP0 : P x.1 x.2 = K.zero := hP_deg x.1 x.2 hgt
      show C.dSmul (P x.1 x.2) (C.resF (C.divF (polyMonomial K x.1 x.2))) = C.dZero
      rw [hP0, C.dSmul_zero_scalar]
    · intro x hxreg hxnot
      exfalso
      apply hxnot
      have hle := (regIdxList_spec d x).mp hxreg
      apply List.mem_flatMap.mpr
      refine ⟨x.1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨x.2, List.mem_range.mpr (by omega), rfl⟩⟩
  rw [hreindex]
  apply listSum_congr C.dZero C.dAdd
  intro i _
  have hPi : P i.1 i.2 = K.frobInv (cartierManinEntry K C.f r i) :=
    nabla_polyMul_monomial K C.f r i
  show C.dSmul (P i.1 i.2) (C.resF (C.divF (polyMonomial K i.1 i.2))) =
    C.dSmul (K.frobInv (cartierManinEntry K C.f r i)) (C.resF (C.divF (polyMonomial K i.1 i.2)))
  rw [hPi]

end StohrVoloch

private theorem main_proof :
    ∀ (K : PerfectCharPField) (d : Nat) (_hd : 3 ≤ d) (C : PlaneCurveCartier K d),
      (ListNoDup (regIdxList d) ∧
       (∀ r : Nat × Nat, r ∈ regIdxList d ↔ r.1 + r.2 + 3 ≤ d) ∧
       (regIdxList d).length = (d - 1) * (d - 2) / 2) ∧
      (∀ (h : Poly2 K), HasDeg K h (d - 3) →
        HasDeg K (nabla K (polyMul K (polyPow K C.f (K.p - 1)) h)) (d - 3) ∧
        C.cartier (C.resF (C.divF h)) =
          C.resF (C.divF (nabla K (polyMul K (polyPow K C.f (K.p - 1)) h)))) ∧
      (∀ r : Nat × Nat, r ∈ regIdxList d →
        C.cartier (C.resF (C.divF (polyMonomial K r.1 r.2))) =
          listSum C.dZero C.dAdd
            (fun i => C.dSmul (K.frobInv (cartierManinEntry K C.f r i))
              (C.resF (C.divF (polyMonomial K i.1 i.2))))
            (regIdxList d)) := fun _ d hd C =>
  ⟨⟨regIdxList_nodup d, regIdxList_spec d, regIdxList_length d⟩,
   fun h hh => stohr_voloch hd C h hh,
   fun r hr => cartier_manin_basis hd C r hr⟩

end OMA.S_mo_247925

theorem OMA.solution : type_of% @OMA.S_mo_247925.main :=
  OMA.S_mo_247925.main_proof
