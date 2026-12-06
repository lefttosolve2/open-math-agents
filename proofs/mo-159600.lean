import OMAStatements.S_mo_159600

namespace OMA.P159600
open OMA.S_mo_159600

def E {n k : ℕ} (b : Cell n → Fin k → Bool) (p : Cell n) (d : Fin k) : Bool :=
  match neighbor p d.val with
  | none => false
  | some q => if h : opposite d.val < k then b q ⟨opposite d.val, h⟩ else false

theorem match_iff {n k : ℕ} (b : Cell n → Fin k → Bool) :
    (∀ (p : Cell n) (d : Fin k), b p d = true ↔ ∃ (q : Cell n) (e : Fin k),
      neighbor p d.val = some q ∧ e.val = opposite d.val ∧ b q e = true) ↔
    ∀ p d, b p d = E b p d := by
  apply forall_congr'; intro p; apply forall_congr'; intro d
  have : (∃ (q : Cell n) (e : Fin k),
      neighbor p d.val = some q ∧ e.val = opposite d.val ∧ b q e = true) ↔ E b p d = true := by
    unfold E
    rcases neighbor p d.val with _ | q
    · simp
    · simp only [Option.some.injEq]
      constructor
      · rintro ⟨q', e, rfl, he, hb⟩
        have : opposite d.val < k := he ▸ e.isLt
        rw [dif_pos this]; convert hb; omega
      · intro h
        split_ifs at h with h1
        exact ⟨q, _, rfl, rfl, h⟩
  rw [this]; cases b p d <;> cases E b p d <;> simp

def code (f : Fin 4 → Bool) : ℕ :=
  (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat

def phi (b : Cell 4 → Fin 4 → Bool) : List ℕ :=
  [code (b (3,3)), code (b (3,2)), code (b (3,1)), code (b (3,0)),
   code (b (2,3)), code (b (2,2)), code (b (2,1)), code (b (2,0)),
   code (b (1,3)), code (b (1,2)), code (b (1,1)), code (b (1,0)),
   code (b (0,3)), code (b (0,2)), code (b (0,1)), code (b (0,0))]

def locL (l : List ℕ) (a : ℕ) : Prop :=
  a % 2 = (if l.length / 4 = 0 then 0 else l.getD 3 0 / 2 % 2) ∧
  a / 4 % 2 = (if l.length % 4 = 0 then 0 else l.getD 0 0 / 8 % 2) ∧
  (l.length / 4 = 3 → a / 2 % 2 = 0) ∧ (l.length % 4 = 3 → a / 8 % 2 = 0)

def LocAll : List ℕ → Prop
  | [] => True
  | a :: l => LocAll l ∧ locL l a

theorem code0 (f : Fin 4 → Bool) : code f % 2 = (f 0).toNat := by
  unfold code; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> simp
theorem code1 (f : Fin 4 → Bool) : code f / 2 % 2 = (f 1).toNat := by
  unfold code; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> simp
theorem code2 (f : Fin 4 → Bool) : code f / 4 % 2 = (f 2).toNat := by
  unfold code; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> simp
theorem code3 (f : Fin 4 → Bool) : code f / 8 % 2 = (f 3).toNat := by
  unfold code; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> simp

theorem toNat_inj' (x y : Bool) : x.toNat = y.toNat ↔ x = y := by cases x <;> cases y <;> simp

theorem toNat_eq_zero (x : Bool) : x.toNat = 0 ↔ x = false := by cases x <;> simp

theorem locAll_phi (b : Cell 4 → Fin 4 → Bool) :
    (∀ p d, b p d = E b p d) ↔ LocAll (phi b) := by
  simp only [phi, LocAll, locL, List.length_cons, List.length_nil, List.getD_cons_succ,
    List.getD_cons_zero, code0, code1, code2, code3, toNat_eq_zero]
  norm_num
  simp only [toNat_inj', Fin.forall_fin_succ]
  simp [E, neighbor, offset, opposite]
  constructor <;> intro h <;> casesm* _ ∧ _
  all_goals (repeat' apply And.intro)
  all_goals first | assumption | (apply Eq.symm; assumption)


def candL (n : ℕ) (l : List ℕ) : List ℕ :=
  let N := cond (n / 4 == 0) 0 (l.getD 3 0 / 2 % 2)
  let W := cond (n % 4 == 0) 0 (l.getD 0 0 / 8 % 2)
  let b := N + 4 * W
  b :: (cond (n / 4 == 3) [] [b + 2] ++ cond (n % 4 == 3) [] [b + 8] ++
    cond (n / 4 == 3 || n % 4 == 3) [] [b + 10])

def go : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 1
  | r+1, m, l => ((candL (15 - r) l).map
      (fun a => cond (Nat.testBit m a) 0 (go r (m ||| (1 <<< a)) (a :: l)))).sum

def ext : ℕ → List ℕ → List (List ℕ)
  | 0, l => [l]
  | r+1, l => (candL (15 - r) l).flatMap (fun a => cond (l.contains a) [] (ext r (a :: l)))

theorem go16 : go 16 0 [] = 652 := by decide +kernel

theorem go_ext (r : ℕ) : ∀ (m : ℕ) (l : List ℕ), (∀ a, Nat.testBit m a = l.contains a) →
    go r m l = (ext r l).length := by
  induction r with
  | zero => intro m l _; rfl
  | succ r ih =>
    intro m l hm
    simp only [go, ext, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro a _
    rw [hm a]
    cases h : l.contains a
    · simp only [cond_false]
      apply ih
      intro x
      rw [Nat.testBit_or, hm x, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hx : x = a
      · simp [hx]
      · simp [hx, Ne.symm hx]
    · rfl

def Q (s : List ℕ) : Prop := s.Nodup ∧ (∀ a ∈ s, a < 16) ∧ LocAll s

theorem cand_iff (l : List ℕ) (a : ℕ) (hn : l.length < 16) :
    a ∈ candL l.length l ↔ a < 16 ∧ locL l a := by
  have h1 : l.getD 3 0 / 2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : l.getD 0 0 / 8 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold candL locL
  generalize l.getD 3 0 / 2 % 2 = N at *
  generalize l.getD 0 0 / 8 % 2 = W at *
  generalize l.length = n at *
  cases ha : (n / 4 == 0) <;> cases hb : (n % 4 == 0) <;> cases hc : (n / 4 == 3) <;>
    cases hd : (n % 4 == 3) <;> simp only [beq_iff_eq, beq_eq_false_iff_ne] at ha hb hc hd <;>
    simp [ha, hb, hc, hd] <;> omega

theorem locAll_append (t l : List ℕ) (h : LocAll (t ++ l)) : LocAll l := by
  induction t with
  | nil => simpa using h
  | cons x t ih => exact ih h.1

theorem Q_suffix (t l : List ℕ) (h : Q (t ++ l)) : Q l :=
  ⟨h.1.sublist (List.sublist_append_right _ _),
    fun a ha => h.2.1 a (List.mem_append_right _ ha), locAll_append t l h.2.2⟩

theorem Q_cons (a : ℕ) (l : List ℕ) : Q (a :: l) ↔ Q l ∧ a ∉ l ∧ a < 16 ∧ locL l a := by
  unfold Q; simp only [List.nodup_cons, List.mem_cons, LocAll]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨h2, fun x hx => h3 x (Or.inr hx), h4⟩, h1, h3 a (Or.inl rfl), h5⟩
  · rintro ⟨⟨h2, h3, h4⟩, h1, h6, h5⟩
    refine ⟨⟨h1, h2⟩, ?_, h4, h5⟩
    rintro x (rfl | hx)
    · exact h6
    · exact h3 x hx

theorem ext_len (r : ℕ) : ∀ l s, s ∈ ext r l → s.length = r + l.length := by
  induction r with
  | zero => intro l s h; simp [ext] at h; simp [h]
  | succ r ih =>
    intro l s h
    simp only [ext, List.mem_flatMap] at h
    obtain ⟨a, _, h⟩ := h
    cases hc : l.contains a <;> simp only [hc, cond_true, cond_false] at h
    · rw [ih _ _ h]; simp; omega
    · simp at h

theorem ext_suffix (r : ℕ) : ∀ l s, s ∈ ext r l → ∃ t, s = t ++ l ∧ t.length = r := by
  induction r with
  | zero => intro l s h; simp [ext] at h; exact ⟨[], by simp [h], rfl⟩
  | succ r ih =>
    intro l s h
    simp only [ext, List.mem_flatMap] at h
    obtain ⟨a, _, h⟩ := h
    cases hc : l.contains a <;> simp only [hc, cond_true, cond_false] at h
    · obtain ⟨t, rfl, ht⟩ := ih _ _ h
      exact ⟨t ++ [a], by simp, by simp [ht]⟩
    · simp at h

theorem mem_ext (r : ℕ) : ∀ l s, l.length + r = 16 → Q l →
    (s ∈ ext r l ↔ s.length = 16 ∧ Q s ∧ ∃ t, s = t ++ l) := by
  induction r with
  | zero =>
    intro l s hl hq
    simp only [ext, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by omega, hq, [], rfl⟩
    · rintro ⟨h1, -, t, rfl⟩
      have : t.length = 0 := by simp at h1; omega
      simp [List.length_eq_zero_iff.mp this]
  | succ r ih =>
    intro l s hl hq
    have hlen : l.length = 15 - r := by omega
    simp only [ext, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, h⟩
      cases hc : l.contains a <;> simp only [hc, cond_true, cond_false] at h
      · have hal : a ∉ l := by simpa using hc
        rw [← hlen, cand_iff l a (by omega)] at ha
        have hq' : Q (a :: l) := (Q_cons a l).2 ⟨hq, hal, ha⟩
        obtain ⟨h1, h2, t, rfl⟩ := (ih (a :: l) s (by simp; omega) hq').1 h
        exact ⟨h1, h2, t ++ [a], by simp⟩
      · simp at h
    · rintro ⟨h1, h2, t, rfl⟩
      rcases List.eq_nil_or_concat t with ht | ⟨t', a, rfl⟩
      · subst ht; simp at h1; omega
      · rw [List.concat_eq_append] at h1 h2 ⊢
        have e : t' ++ [a] ++ l = t' ++ (a :: l) := by simp
        rw [e] at h2 ⊢
        have hq' := Q_suffix _ _ h2
        obtain ⟨-, hal, ha16, hloc⟩ := (Q_cons a l).1 hq'
        refine ⟨a, ?_, ?_⟩
        · rw [← hlen, cand_iff l a (by omega)]; exact ⟨ha16, hloc⟩
        · have hc : l.contains a = false := by simpa using hal
          rw [hc, cond_false, ih (a :: l) _ (by simp; omega) hq']
          exact ⟨by simpa [e] using h1, h2, t', rfl⟩

theorem candL_nodup (n : ℕ) (l : List ℕ) : (candL n l).Nodup := by
  unfold candL
  generalize (cond (n / 4 == 0) 0 (l.getD 3 0 / 2 % 2) + 4 * cond (n % 4 == 0) 0 (l.getD 0 0 / 8 % 2)) = b
  cases (n / 4 == 3) <;> cases (n % 4 == 3) <;> simp

theorem ext_nodup (r : ℕ) : ∀ l, (ext r l).Nodup := by
  induction r with
  | zero => intro l; simp [ext]
  | succ r ih =>
    intro l
    simp only [ext]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · cases l.contains a
      · exact ih _
      · simp
    · refine (candL_nodup _ l).imp ?_
      intro a b hab
      show List.Disjoint (cond (l.contains a) [] (ext r (a::l))) (cond (l.contains b) [] (ext r (b::l)))
      cases ha : l.contains a
      · cases hb : l.contains b
        · simp only [cond_false]
          rw [List.disjoint_left]
          intro s hs1 hs2
          apply hab
          obtain ⟨t1, rfl, h1⟩ := ext_suffix r _ _ hs1
          obtain ⟨t2, e, h2⟩ := ext_suffix r _ _ hs2
          have := (List.append_inj e (by omega)).2
          simpa using this
        · simp
      · simp

def psi (s : List ℕ) : Cell 4 → Fin 4 → Bool :=
  fun p d => Nat.testBit (s.getD (15 - (4 * p.1.val + p.2.val)) 0) d.val

theorem testBit_code (f : Fin 4 → Bool) (d : Fin 4) : Nat.testBit (code f) d.val = f d := by
  fin_cases d <;> (cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    simp [code, h0, h1, h2, h3] <;> decide)

theorem code_testBit : ∀ a < 16, code (fun d : Fin 4 => Nat.testBit a d.val) = a := by decide

theorem code_lt (f : Fin 4 → Bool) : code f < 16 := by
  unfold code; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

theorem code_inj {f g : Fin 4 → Bool} (h : code f = code g) : f = g := by
  funext d; rw [← testBit_code f d, ← testBit_code g d, h]

def cellOf (i : Fin 16) : Cell 4 := (⟨3 - i.val / 4, by omega⟩, ⟨3 - i.val % 4, by omega⟩)

theorem cellOf_bij : Function.Bijective cellOf := by decide

theorem phi_eq (b : Cell 4 → Fin 4 → Bool) : phi b = List.ofFn (fun i => code (b (cellOf i))) := by
  simp [phi, List.ofFn_succ, cellOf]

theorem psi_phi (b : Cell 4 → Fin 4 → Bool) : psi (phi b) = b := by
  funext p d
  rcases p with ⟨i, j⟩
  simp only [psi]
  fin_cases i <;> fin_cases j <;> simp [phi, testBit_code]

theorem phi_psi (s : List ℕ) (hl : s.length = 16) (hs : ∀ a ∈ s, a < 16) : phi (psi s) = s := by
  match s, hl, hs with
  | [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15], _, hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp [phi, psi]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact code_testBit _ (hs _ (by simp))

theorem bij_iff (b : Cell 4 → Fin 4 → Bool) : Function.Bijective b ↔ (phi b).Nodup := by
  rw [phi_eq, List.nodup_ofFn, Fintype.bijective_iff_injective_and_card]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  norm_num
  constructor
  · intro h x y hxy
    exact cellOf_bij.1 (h (code_inj hxy))
  · intro h x y hxy
    obtain ⟨x', rfl⟩ := cellOf_bij.2 x
    obtain ⟨y', rfl⟩ := cellOf_bij.2 y
    rw [h (show code (b (cellOf x')) = code (b (cellOf y')) by rw [hxy])]

theorem phi_lt (b : Cell 4 → Fin 4 → Bool) : ∀ a ∈ phi b, a < 16 := by
  rw [phi_eq]; intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact code_lt _

theorem part1 : solutionCount 4 4 = 652 := by
  classical
  unfold solutionCount
  have hext : ∀ s, s ∈ ext 16 [] ↔ s.length = 16 ∧ Q s := by
    intro s; rw [mem_ext 16 [] s (by simp) ⟨by simp, by simp, trivial⟩]; simp
  have e : { b : Cell 4 → Fin 4 → Bool // IsSolution b } ≃ { s : List ℕ // s ∈ (ext 16 []).toFinset } :=
    { toFun := fun b => ⟨phi b.1, by
        rw [List.mem_toFinset, hext]
        obtain ⟨h1, h2⟩ := b.2
        refine ⟨by simp [phi], (bij_iff _).1 h1, phi_lt _, ?_⟩
        exact (locAll_phi _).1 ((match_iff _).1 h2)⟩
      invFun := fun s => ⟨psi s.1, by
        obtain ⟨h1, h2, h3, h4⟩ := (hext _).1 (List.mem_toFinset.1 s.2)
        have := phi_psi s.1 h1 h3
        refine ⟨(bij_iff _).2 (by rw [this]; exact h2), (match_iff _).2 ((locAll_phi _).2 (by rw [this]; exact h4))⟩⟩
      left_inv := fun b => Subtype.ext (psi_phi b.1)
      right_inv := fun s => by
        obtain ⟨h1, h2, h3, h4⟩ := (hext _).1 (List.mem_toFinset.1 s.2)
        exact Subtype.ext (phi_psi s.1 h1 h3) }
  rw [Fintype.card_congr e, Fintype.card_coe, List.toFinset_card_of_nodup (ext_nodup 16 []),
    ← go_ext 16 0 [] (by simp), go16]

end OMA.P159600

namespace OMA.P159600b
open OMA.S_mo_159600 OMA.P159600

theorem low_bound (B : ℕ) (c : ℕ → ℕ) (hc : ∀ m, c m < B) :
    ∀ n, ∑ m ∈ Finset.range n, c m * B ^ m < B ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (c n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ (hc n)
    nlinarith

theorem digit {ι : Type*} [Fintype ι] (e a : ι → ℕ) (B n : ℕ)
    (hB : ∀ m, ∑ i with e i = m, a i < B) :
    (∑ i, a i * B ^ e i) / B ^ n % B = ∑ i with e i = n, a i := by
  classical
  have hpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hB 0)
  set c : ℕ → ℕ := fun m => ∑ i with e i = m, a i with hc
  -- low part
  have hL : ∑ i with e i < n, a i * B ^ e i = ∑ m ∈ Finset.range n, c m * B ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i => e i < n))
      (t := Finset.range n) (g := e) (by intro i hi; simpa using hi)]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hc]; simp only [Finset.sum_mul]
    rw [Finset.filter_filter]
    apply Finset.sum_congr
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hm, h⟩
    · intro i hi; simp only [Finset.mem_filter] at hi; rw [hi.2]
  have hM : ∑ i with e i = n, a i * B ^ e i = c n * B ^ n := by
    rw [hc]; simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi; simp only [Finset.mem_filter] at hi; rw [hi.2]
  have hH : ∑ i with ¬ e i ≤ n, a i * B ^ e i =
      B ^ n * (B * ∑ i with ¬ e i ≤ n, a i * B ^ (e i - n - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi; simp only [Finset.mem_filter] at hi
    rw [← mul_assoc, ← mul_assoc, mul_comm (B ^ n * B), mul_assoc, ← pow_succ, ← pow_add]
    congr 2; omega
  have hsplit : ∑ i, a i * B ^ e i = ∑ i with e i < n, a i * B ^ e i +
      ∑ i with e i = n, a i * B ^ e i + ∑ i with ¬ e i ≤ n, a i * B ^ e i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => e i ≤ n)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => e i ≤ n) (fun i => e i < n)]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    · apply Finset.sum_congr; ext i; simp; omega; intros; rfl
    · apply Finset.sum_congr; ext i; simp; omega; intros; rfl
  have hlow := low_bound B c (fun m => hB m) n
  rw [hsplit, hL, hM, hH]
  set H := ∑ i with ¬ e i ≤ n, a i * B ^ (e i - n - 1)
  have hBn : 0 < B ^ n := pow_pos hpos n
  rw [show ∑ m ∈ Finset.range n, c m * B ^ m + c n * B ^ n + B ^ n * (B * H) =
      ∑ m ∈ Finset.range n, c m * B ^ m + B ^ n * (c n + B * H) by ring]
  rw [Nat.add_mul_div_left _ _ hBn, Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hB n)]

theorem digit_count {ι : Type*} [Fintype ι] (W : ι → ℕ) (B n : ℕ) (hB : Fintype.card ι < B) :
    (∑ i, B ^ W i) / B ^ n % B = (Finset.univ.filter (fun i => W i = n)).card := by
  classical
  have := digit W (fun _ => 1) B n (fun m => by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact lt_of_le_of_lt (Finset.card_le_univ _) hB)
  simpa using this

theorem digit_inj {ι : Type*} [Fintype ι] (e : ι → ℕ) (he : Function.Injective e) (a : ι → ℕ)
    (B : ℕ) (ha : ∀ i, a i < B) (i0 : ι) : (∑ i, a i * B ^ e i) / B ^ (e i0) % B = a i0 := by
  classical
  have hs : ∀ j, Finset.univ.filter (fun i => e i = e j) = {j} := by
    intro j; ext i; simp [he.eq_iff]
  rw [digit e a B (e i0)]
  · rw [hs]; simp
  · intro m
    by_cases h : ∃ j, e j = m
    · obtain ⟨j, rfl⟩ := h; rw [hs]; simpa using ha j
    · push_neg at h
      have : Finset.univ.filter (fun i => e i = m) = ∅ := by
        ext i; simp [h i]
      rw [this]; simpa using lt_of_le_of_lt (Nat.zero_le _) (ha i0)

abbrev C := Cell 16

def bitsOf (t : Fin 256) : Fin 8 → Bool := fun d => Nat.testBit t.val d.val

theorem bitsOf_bij : Function.Bijective bitsOf := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · exact congrFun h ⟨i, hi⟩
  · have h8 : (256 : ℕ) ≤ 2 ^ i := by
      calc (256 : ℕ) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt h8),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.isLt h8)]

def slot (p : C) (d : ℕ) : ℕ := 257 ^ (256 + 8 * (16 * p.1.val + p.2.val) + d)
def bn (t : Fin 256) (d : ℕ) : ℕ := if Nat.testBit t.val d then 1 else 0
def wt (p : C) (t : Fin 256) : ℕ :=
  257 ^ t.val + (∑ d : Fin 8,
      match neighbor p d.val with
      | none => (bn t d.val + 1) * slot p d.val
      | some q => bn t d.val * slot p d.val + (1 - bn t d.val) * slot q (opposite d.val))

theorem gen_count (B : ℕ) (hB : Fintype.card (C → Fin 256) < B) (w : C → Fin 256 → ℕ) (T : ℕ) :
    (∏ p : C, ∑ t : Fin 256, B ^ w p t) / B ^ T % B =
      (Finset.univ.filter (fun f : C → Fin 256 => ∑ p, w p (f p) = T)).card := by
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_pow_eq_pow_sum]
  exact digit_count _ B T hB

theorem card_lt : Fintype.card (C → Fin 256) < 2 ^ 2049 := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

def G (B : ℕ) : ℕ :=
  let base : ℕ := B
  let slot (p : Cell 16) (d : ℕ) : ℕ :=
    257 ^ (256 + 8 * (16 * p.1.val + p.2.val) + d)
  let weight (p : Cell 16) (t : Fin 256) : ℕ :=
    257 ^ t.val + (∑ d : Fin 8,
      let bit : ℕ := if Nat.testBit t.val d.val then 1 else 0
      match neighbor p d.val with
      | none => (bit + 1) * slot p d.val
      | some q => bit * slot p d.val + (1 - bit) * slot q (opposite d.val))
  let target : ℕ := ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val
  ((∏ p : Cell 16, ∑ t : Fin 256, base ^ weight p t) / base ^ target) % base

theorem dcv_G : diagonalCountValue = G (2 ^ 2049) := rfl

theorem G_count (B : ℕ) (hB : Fintype.card (C → Fin 256) < B) : G B =
    (Finset.univ.filter (fun f : C → Fin 256 => ∑ p, wt p (f p) =
      ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val)).card := by
  dsimp only [G]
  rw [gen_count B hB]
  rfl

theorem dcv_count' : diagonalCountValue =
    (Finset.univ.filter (fun f : C → Fin 256 => ∑ p, wt p (f p) =
      ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val)).card := by
  rw [dcv_G, G_count _ card_lt]



theorem opp_lt (d : Fin 8) : opposite d.val < 8 := by
  fin_cases d <;> decide

theorem opp_opp (d : Fin 8) : opposite (opposite d.val) = d.val := by
  fin_cases d <;> decide

theorem nb_symm (p q : C) (d : Fin 8) (h : neighbor p d.val = some q) :
    neighbor q (opposite d.val) = some p := by
  rcases d with ⟨d, hd⟩
  rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
  rcases q with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
  simp only at h ⊢
  interval_cases d <;>
  · simp only [neighbor, offset, opposite] at h ⊢
    norm_num at h ⊢
    omega


def sx (x : C × Fin 8) : ℕ := 256 + 8 * (16 * x.1.1.val + x.1.2.val) + x.2.val

def inc (f : C → Fin 256) (x : C × Fin 8) : ℕ :=
  match neighbor x.1 x.2.val with
  | none => 1
  | some q => 1 - bn (f q) (opposite x.2.val)

def cf (f : C → Fin 256) (x : C × Fin 8) : ℕ := bn (f x.1) x.2.val + inc f x

def sig (x : C × Fin 8) : C × Fin 8 :=
  match neighbor x.1 x.2.val with
  | none => x
  | some q => (q, ⟨opposite x.2.val, opp_lt x.2⟩)

theorem sig_sig (x : C × Fin 8) : sig (sig x) = x := by
  rcases x with ⟨p, d⟩
  unfold sig
  rcases h : neighbor p d.val with _ | q
  · simp [h]
  · simp only [h]
    rw [nb_symm p q d h]
    simp only
    ext <;> simp [opp_opp]

def Nt (f : C → Fin 256) (x : C × Fin 8) : ℕ :=
  match neighbor x.1 x.2.val with
  | none => slot x.1 x.2.val
  | some q => (1 - bn (f x.1) x.2.val) * slot q (opposite x.2.val)

theorem slot_sx (x : C × Fin 8) : slot x.1 x.2.val = 257 ^ sx x := rfl

theorem Nt_sum (f : C → Fin 256) : ∑ x, Nt f x = ∑ x, inc f x * 257 ^ sx x := by
  refine Fintype.sum_equiv ⟨sig, sig, sig_sig, sig_sig⟩ _ _ (fun x => ?_)
  show Nt f x = inc f (sig x) * 257 ^ sx (sig x)
  rcases x with ⟨p, d⟩
  unfold Nt sig
  rcases h : neighbor p d.val with _ | q
  · simp only [h, inc, ← slot_sx]; ring
  · simp only [h, inc, ← slot_sx]
    rw [nb_symm p q d h]
    simp only [opp_opp]

theorem wt_sum (f : C → Fin 256) :
    ∑ p, wt p (f p) = ∑ p, 257 ^ (f p).val + ∑ x, cf f x * 257 ^ sx x := by
  have h1 : ∀ p, wt p (f p) = 257 ^ (f p).val +
      ∑ d : Fin 8, (bn (f p) d.val * slot p d.val + Nt f (p, d)) := by
    intro p
    unfold wt Nt
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    simp only
    rcases neighbor p d.val with _ | q
    · simp only; ring
    · simp only
  simp only [h1, Finset.sum_add_distrib]
  refine congrArg (fun z => ∑ x, 257 ^ (f x).val + z) ?_
  simp only [cf, add_mul, Finset.sum_add_distrib, ← Nt_sum]
  simp only [← slot_sx]
  rw [← Fintype.sum_prod_type' (fun (p : C) (d : Fin 8) => bn (f p) d.val * slot p d.val),
    ← Fintype.sum_prod_type' (fun (p : C) (d : Fin 8) => Nt f (p, d))]


theorem digits_zero (B : ℕ) (hB : 2 ≤ B) : ∀ y : ℕ, (∀ n, y / B ^ n % B = 0) → y = 0 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro h
  by_contra hy
  have hyy : y / B < y := Nat.div_lt_self (by omega) (by omega)
  have h1 := ih (y / B) hyy (fun n => by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h (n+1))
  have h0 := h 0
  simp only [pow_zero, Nat.div_one] at h0
  have := Nat.mod_add_div y B
  rw [h1, h0] at this
  omega

theorem digits_ext (B : ℕ) (hB : 2 ≤ B) : ∀ x y : ℕ,
    (∀ n, x / B ^ n % B = y / B ^ n % B) → x = y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro y h
  have h0 := h 0
  simp only [pow_zero, Nat.div_one] at h0
  by_cases hx : x = 0
  · subst hx
    exact (digits_zero B hB y (fun n => by rw [← h n]; simp)).symm
  · have hxx : x / B < x := Nat.div_lt_self (by omega) (by omega)
    have := ih (x / B) hxx (y / B) (fun n => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']; exact h (n+1))
    rw [← Nat.mod_add_div x B, ← Nat.mod_add_div y B, h0, this]

theorem target_digit (n : ℕ) :
    (∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val) / 257 ^ n % 257 = if n < 2304 then 1 else 0 := by
  have := digit (fun j : Fin (256 + 8 * 256) => j.val) (fun _ => 1) 257 n (fun m => by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    calc _ ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter] at ha hb
          exact Fin.ext (ha.2.trans hb.2.symm)
      _ < 257 := by norm_num)
  simp only [one_mul] at this
  rw [this]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  split_ifs with hn
  · rw [Finset.card_eq_one]
    exact ⟨⟨n, by omega⟩, by ext j; simp [Fin.ext_iff]⟩
  · rw [Finset.card_eq_zero]
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega

theorem sx_inj : Function.Injective sx := by
  rintro ⟨⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩, ⟨a3, ha3⟩⟩ ⟨⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩, ⟨b3, hb3⟩⟩ h
  simp only [sx] at h
  have e1 : a1 = b1 := by omega
  have e2 : a2 = b2 := by omega
  have e3 : a3 = b3 := by omega
  subst e1 e2 e3; rfl

theorem sx_ge (x : C × Fin 8) : 256 ≤ sx x := by unfold sx; omega
theorem sx_lt (x : C × Fin 8) : sx x < 2304 := by
  rcases x with ⟨⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩, ⟨a3, ha3⟩⟩; simp only [sx]; omega

theorem cf_le (f : C → Fin 256) (x : C × Fin 8) : cf f x ≤ 2 := by
  unfold cf inc bn
  rcases neighbor x.1 x.2.val with _ | q <;> simp only <;> split_ifs <;> omega

theorem fiber_bound (f : C → Fin 256) (m : ℕ) :
    ∑ p, (if (f p).val = m then 1 else 0) + ∑ x, (if sx x = m then cf f x else 0) < 257 := by
  by_cases hm : m < 256
  · have h2 : ∑ x, (if sx x = m then cf f x else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; rw [if_neg]; have := sx_ge x; omega
    have h1 : ∑ p : C, (if (f p).val = m then 1 else 0) ≤ ∑ p : C, 1 :=
      Finset.sum_le_sum (fun p _ => by split_ifs <;> omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    omega
  · have h1 : ∑ p : C, (if (f p).val = m then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro p _; rw [if_neg]; have := (f p).isLt; omega
    rw [h1, zero_add]
    by_cases hx : ∃ x0, sx x0 = m
    · obtain ⟨x0, rfl⟩ := hx
      have : ∀ x, (if sx x = sx x0 then cf f x else 0) = if x = x0 then cf f x else 0 := by
        intro x; simp only [sx_inj.eq_iff]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := cf_le f x0; omega
    · push_neg at hx
      rw [Finset.sum_eq_zero (fun x _ => by rw [if_neg (hx x)])]; norm_num

theorem S_digit (f : C → Fin 256) (n : ℕ) :
    (∑ p, 257 ^ (f p).val + ∑ x, cf f x * 257 ^ sx x) / 257 ^ n % 257 =
      ∑ p, (if (f p).val = n then 1 else 0) + ∑ x, (if sx x = n then cf f x else 0) := by
  classical
  have key := digit (ι := C ⊕ (C × Fin 8)) (Sum.elim (fun p => (f p).val) sx)
    (Sum.elim (fun _ => 1) (cf f)) 257 n (fun m => by
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact fiber_bound f m)
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type] at key
  simp only [Sum.elim_inl, Sum.elim_inr, one_mul] at key
  exact key

def T : ℕ := ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val

theorem cf_iff (f : C → Fin 256) (p : C) (d : Fin 8) :
    cf f (p, d) = 1 ↔ (bitsOf (f p) d = true ↔ ∃ (q : C) (e : Fin 8),
      neighbor p d.val = some q ∧ e.val = opposite d.val ∧ bitsOf (f q) e = true) := by
  unfold cf inc bn bitsOf
  simp only
  rcases h : neighbor p d.val with _ | q
  · simp
  · simp only [Option.some.injEq]
    have : (∃ (q' : C) (e : Fin 8), q = q' ∧ e.val = opposite d.val ∧ Nat.testBit (f q').val e.val = true)
        ↔ Nat.testBit (f q).val (opposite d.val) = true := by
      constructor
      · rintro ⟨q', e, rfl, he, hb⟩; rw [← he]; exact hb
      · intro hb; exact ⟨q, ⟨opposite d.val, opp_lt d⟩, rfl, rfl, hb⟩
    rw [this]
    split_ifs with h1 h2 h2 <;> simp_all

theorem main_iff (f : C → Fin 256) :
    ∑ p, wt p (f p) = T ↔ (Function.Bijective f ∧ ∀ x, cf f x = 1) := by
  rw [wt_sum]
  have hT : ∀ n, T / 257 ^ n % 257 = if n < 2304 then 1 else 0 := target_digit
  constructor
  · intro h
    have hd : ∀ n, ∑ p, (if (f p).val = n then 1 else 0) + ∑ x, (if sx x = n then cf f x else 0)
        = if n < 2304 then 1 else 0 := by
      intro n; rw [← S_digit, h, hT]
    refine ⟨?_, ?_⟩
    · rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨?_, by simp⟩
      intro j
      have := hd j.val
      have h2 : ∑ x, (if sx x = j.val then cf f x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; rw [if_neg]; have := sx_ge x; have := j.isLt; omega
      rw [h2, if_pos (by have := j.isLt; omega)] at this
      by_contra hc
      push_neg at hc
      rw [Finset.sum_eq_zero (fun p _ => by rw [if_neg (fun e => hc p (Fin.ext e))])] at this
      omega
    · intro x
      have := hd (sx x)
      have h1 : ∑ p : C, (if (f p).val = sx x then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro p _; rw [if_neg]; have := (f p).isLt; have := sx_ge x; omega
      have e : ∀ y, (if sx y = sx x then cf f y else 0) = if y = x then cf f y else 0 := by
        intro y; simp only [sx_inj.eq_iff]
      simp only [h1, e, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add] at this
      rw [this, if_pos (sx_lt x)]
  · rintro ⟨hb, hc⟩
    apply digits_ext 257 (by norm_num)
    intro n
    rw [S_digit, hT]
    simp only [hc]
    by_cases hn : n < 256
    · have h2 : ∑ x, (if sx x = n then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; rw [if_neg]; have := sx_ge x; omega
      obtain ⟨p0, hp0⟩ := hb.2 ⟨n, hn⟩
      have e : ∀ p, (if (f p).val = n then 1 else 0) = if p = p0 then 1 else 0 := by
        intro p
        have : (f p).val = n ↔ p = p0 := by
          constructor
          · intro h; apply hb.1; rw [hp0]; exact Fin.ext h
          · rintro rfl; rw [hp0]
        simp only [this]
      simp only [h2, e, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_zero]
      rw [if_pos (by omega)]
    · have h1 : ∑ p : C, (if (f p).val = n then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro p _; rw [if_neg]; have := (f p).isLt; omega
      rw [h1, zero_add]
      by_cases hn2 : n < 2304
      · let m := n - 256
        let x0 : C × Fin 8 := ((⟨m / 128, by omega⟩, ⟨m / 8 % 16, by omega⟩), ⟨m % 8, by omega⟩)
        have hx0 : sx x0 = n := by simp only [sx, x0, m]; omega
        have e : ∀ y, (if sx y = n then 1 else 0) = if y = x0 then 1 else 0 := by
          intro y; rw [← hx0]; simp only [sx_inj.eq_iff]
        simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [if_pos hn2]
      · rw [if_neg hn2]
        apply Finset.sum_eq_zero; intro x _; rw [if_neg]; have := sx_lt x; omega

theorem part2 : solutionCount 16 8 = diagonalCountValue := by
  classical
  rw [dcv_count']
  change _ = (Finset.univ.filter (fun f : C → Fin 256 => ∑ p, wt p (f p) = T)).card
  unfold solutionCount
  let eb : Fin 256 ≃ (Fin 8 → Bool) := Equiv.ofBijective bitsOf bitsOf_bij
  let e : (C → Fin 256) ≃ (C → Fin 8 → Bool) := Equiv.arrowCongr (Equiv.refl C) eb
  have hP : ∀ f : C → Fin 256, (∑ p, wt p (f p) = T) ↔ IsSolution (e f) := by
    intro f
    rw [main_iff]
    unfold IsSolution
    have he : e f = fun p => bitsOf (f p) := rfl
    rw [he]
    apply and_congr
    · constructor
      · intro h
        exact (bitsOf_bij.comp h : Function.Bijective (bitsOf ∘ f))
      · intro h
        refine ⟨fun a b hab => h.1 (by simp [hab]), fun j => ?_⟩
        obtain ⟨p, hp⟩ := h.2 (bitsOf j)
        exact ⟨p, bitsOf_bij.1 hp⟩
    · constructor
      · intro h p d; exact (cf_iff f p d).1 (h (p, d))
      · intro h x; exact (cf_iff f x.1 x.2).2 (h x.1 x.2)
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e hP).symm

end OMA.P159600b

theorem OMA.solution : type_of% @OMA.S_mo_159600.main := by
  exact ⟨OMA.P159600.part1, OMA.P159600b.part2⟩
