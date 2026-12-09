import OMAReductions.R_arxiv_2611_29726_R1

open scoped BigOperators

namespace OMA.H1Smoothing

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Edges (V : Type) := Multiset (Sym2 V)

def unit (v : V) : V → ℤ := fun w => if w = v then 1 else 0

def flow (v w : V) : V → ℤ := unit v - unit w

def step (e : Sym2 V) (f : (V → ℤ) → ℕ) : (V → ℤ) → ℕ :=
  Sym2.lift ⟨fun v w x => f (x + flow v w) + f (x + flow w v),
    fun _ _ => funext fun _ => Nat.add_comm _ _⟩ e

@[simp] theorem step_mk (v w : V) (f : (V → ℤ) → ℕ) (x : V → ℤ) :
    step s(v,w) f x = f (x + flow v w) + f (x + flow w v) := rfl

instance : LeftCommutative (step (V := V)) := ⟨by
  intro e e' f
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction e' using Sym2.inductionOn with
    | _ c d =>
      funext x
      simp only [step_mk]
      rw [add_right_comm x (flow a b), add_right_comm x (flow b a),
        add_right_comm x (flow b a), add_right_comm x (flow a b)]
      omega⟩

def count (G : Edges V) : (V → ℤ) → ℕ :=
  G.foldr step fun x => if ∀ v, x v = 0 then 1 else 0

abbrev balanced (G : Edges V) : ℕ := count G 0

@[simp] theorem count_zero (x : V → ℤ) :
    count (0 : Edges V) x = if ∀ v, x v = 0 then 1 else 0 := rfl

theorem count_cons (a b : V) (G : Edges V) (x : V → ℤ) :
    count (s(a,b) ::ₘ G) x = count G (x + flow a b) + count G (x + flow b a) := by
  simp only [count, Multiset.foldr_cons, step_mk]

theorem count_loop (v : V) (G : Edges V) (x : V → ℤ) :
    count (s(v,v) ::ₘ G) x = 2 * count G x := by
  simp only [count_cons, flow, sub_self, add_zero, two_mul]

def Avoids (G : Edges V) (v : V) : Prop := ∀ e ∈ G, v ∉ e

theorem count_eq_zero_of_avoids {G : Edges V} {v : V} {x : V → ℤ}
    (h : Avoids G v) (hx : x v ≠ 0) : count G x = 0 := by
  induction G using Multiset.induction_on generalizing x with
  | empty =>
    simp only [count_zero, if_neg (fun hh : ∀ w, x w = 0 => hx (hh v))]
  | cons e S ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : v ≠ a ∧ v ≠ b := by
        simpa [Sym2.mem_iff] using h s(a,b) (Multiset.mem_cons_self _ _)
      have hS : Avoids S v := fun e he => h e (Multiset.mem_cons_of_mem he)
      simp only [count_cons]
      rw [ih hS (by simpa [flow, unit, hab.1, hab.2] using hx),
        ih hS (by simpa [flow, unit, hab.1, hab.2] using hx), add_zero]

theorem smooth_two {v a b : V} (G : Edges V)
    (hv : Avoids G v) (ha : v ≠ a) (hb : v ≠ b) :
    balanced (s(v,a) ::ₘ s(v,b) ::ₘ G) = balanced (s(a,b) ::ₘ G) := by
  simp only [count_cons, zero_add]
  have h₁ : count G (flow v a + flow v b) = 0 :=
    count_eq_zero_of_avoids hv (by simp [flow, unit, ha, hb])
  have h₂ : count G (flow a v + flow b v) = 0 :=
    count_eq_zero_of_avoids hv (by simp [flow, unit, ha, hb])
  rw [h₁, h₂]
  have h₃ : flow v a + flow b v = flow b a := by unfold flow; abel
  have h₄ : flow a v + flow v b = flow a b := by unfold flow; abel
  rw [h₃, h₄]
  omega


-- The transition-system recurrence of Srimani, Verstraëte and Yang (arXiv:2611.29726).
theorem smooth_four {v a b c d : V} (G : Edges V) (hv : Avoids G v)
    (ha : v ≠ a) (hb : v ≠ b) (hc : v ≠ c) (hd : v ≠ d) :
    2 * balanced (s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ s(v,d) ::ₘ G) =
      balanced (s(a,b) ::ₘ s(c,d) ::ₘ G) +
      balanced (s(a,c) ::ₘ s(b,d) ::ₘ G) +
      balanced (s(a,d) ::ₘ s(b,c) ::ₘ G) := by
  simp only [count_cons, zero_add]
  have h0000 : count G (flow v a + flow v b + flow v c + flow v d) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h0001 : count G (flow v a + flow v b + flow v c + flow d v) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h0010 : count G (flow v a + flow v b + flow c v + flow v d) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h0011a : flow v a + flow v b + flow c v + flow d v = flow c a + flow d b := by
    unfold flow; abel
  have h0011b : flow d a + flow c b = flow c a + flow d b := by
    unfold flow; abel
  have h0100 : count G (flow v a + flow b v + flow v c + flow v d) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h0101a : flow v a + flow b v + flow v c + flow d v = flow b a + flow d c := by
    unfold flow; abel
  have h0101b : flow d a + flow b c = flow b a + flow d c := by
    unfold flow; abel
  have h0110a : flow v a + flow b v + flow c v + flow v d = flow b a + flow c d := by
    unfold flow; abel
  have h0110b : flow c a + flow b d = flow b a + flow c d := by
    unfold flow; abel
  have h0111 : count G (flow v a + flow b v + flow c v + flow d v) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h1000 : count G (flow a v + flow v b + flow v c + flow v d) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h1001a : flow a v + flow v b + flow v c + flow d v = flow a b + flow d c := by
    unfold flow; abel
  have h1001b : flow a c + flow d b = flow a b + flow d c := by
    unfold flow; abel
  have h1010a : flow a v + flow v b + flow c v + flow v d = flow a b + flow c d := by
    unfold flow; abel
  have h1010b : flow a d + flow c b = flow a b + flow c d := by
    unfold flow; abel
  have h1011 : count G (flow a v + flow v b + flow c v + flow d v) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h1100a : flow a v + flow b v + flow v c + flow v d = flow a c + flow b d := by
    unfold flow; abel
  have h1100b : flow a d + flow b c = flow a c + flow b d := by
    unfold flow; abel
  have h1101 : count G (flow a v + flow b v + flow v c + flow d v) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h1110 : count G (flow a v + flow b v + flow c v + flow v d) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  have h1111 : count G (flow a v + flow b v + flow c v + flow d v) = 0 :=
    count_eq_zero_of_avoids hv (by norm_num [flow, unit, ha, hb, hc, hd])
  simp only [h0000, h0001, h0010, h0100, h0111, h1000, h1011, h1101, h1110, h1111, h0011a, h0011b, h0101a, h0101b, h0110a, h0110b, h1001a, h1001b, h1010a, h1010b, h1100a, h1100b]
  omega


-- Each incidence contributes its opposite endpoint to the vertex star.
def ends (v : V) : Sym2 V → Multiset V :=
  Sym2.lift ⟨fun a b => (if v = a then {b} else 0) + (if v = b then {a} else 0),
    fun _ _ => add_comm _ _⟩

def star (G : Edges V) (v : V) : Multiset V := G.bind (ends v)

@[simp] theorem star_zero (v : V) : star 0 v = 0 := rfl

@[simp] theorem star_cons (a b v : V) (G : Edges V) :
    star (s(a,b) ::ₘ G) v =
      (if v = a then b ::ₘ (if v = b then a ::ₘ star G v else star G v)
       else if v = b then a ::ₘ star G v else star G v) := by
  rw [star, Multiset.cons_bind]
  change ((if v = a then {b} else 0) + (if v = b then {a} else 0)) + star G v = _
  split_ifs <;> simp [Multiset.singleton_add, add_assoc]

@[simp] theorem star_add (G H : Edges V) (v : V) :
    star (G + H) v = star G v + star H v := Multiset.add_bind _ _ _

@[simp] theorem mem_star {a v : V} {G : Edges V} : a ∈ star G v ↔ s(v,a) ∈ G := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    induction e using Sym2.inductionOn with
    | _ b c =>
      by_cases h : v = b <;> by_cases k : v = c <;>
        simp_all [Sym2.eq_iff, or_comm, or_left_comm, or_assoc]

def Loopless (G : Edges V) : Prop := ∀ a, s(a,a) ∉ G

@[simp] theorem loopless_cons {a b : V} {G : Edges V} :
    Loopless (s(a,b) ::ₘ G) ↔ a ≠ b ∧ Loopless G := by
  constructor
  · intro h
    exact ⟨fun e => h a (e ▸ Multiset.mem_cons_self _ _),
      fun v hv => h v (Multiset.mem_cons_of_mem hv)⟩
  · rintro ⟨h, hG⟩ v hv
    rcases Multiset.mem_cons.mp hv with e | hm
    · rcases Sym2.eq_iff.mp e with he | he
      · exact h (he.1.symm.trans he.2)
      · exact h (he.2.symm.trans he.1)
    · exact hG v hm

theorem star_eq_zero {v : V} {G : Edges V} (h : Avoids G v) : star G v = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro a ha
  exact h _ (mem_star.mp ha) (by simp)

theorem avoids_of_star_eq_zero {v : V} {G : Edges V} (h : star G v = 0) : Avoids G v := by
  intro e he hv
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv
  simpa [h] using mem_star.mpr he

def cut (G : Edges V) (v : V) : Edges V := G.filter fun e => v ∉ e

theorem avoids_cut (G : Edges V) (v : V) : Avoids (cut G v) v :=
  fun _ h => (Multiset.mem_filter.mp h).2

theorem star_cut (G : Edges V) (v : V) : star (cut G v) v = 0 :=
  star_eq_zero (avoids_cut G v)

theorem decompose (G : Edges V) (v : V) (h : Loopless G) :
    G = (star G v).map (fun a => s(v,a)) + cut G v := by
  induction G using Multiset.induction_on with
  | empty => simp [cut]
  | cons e G ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, hG⟩ := loopless_cons.mp h
      have hs := ih hG
      by_cases ha : v = a
      · subst a
        simpa [cut, hab, Sym2.mem_iff, Multiset.cons_add] using
          congrArg (fun R => s(v,b) ::ₘ R) hs
      by_cases hb : v = b
      · subst b
        simpa [cut, ha, Sym2.mem_iff, Multiset.cons_add, show s(v,a) = s(a,v) from Sym2.eq_swap] using
          congrArg (fun R => s(a,v) ::ₘ R) hs
      · simpa [cut, ha, hb, Sym2.mem_iff] using congrArg (fun R => s(a,b) ::ₘ R) hs

def Admissible (G : Edges V) := Loopless G ∧ ∀ v,
  (star G v).card = 0 ∨ (star G v).card = 2 ∨ (star G v).card = 4

theorem card_two {S : Multiset V} (h : S.card = 2) :
    ∃ a b, S = a ::ₘ b ::ₘ 0 := by
  obtain ⟨a, T, rfl, hT⟩ := Multiset.card_eq_succ_iff.mp h
  obtain ⟨b, U, rfl, hU⟩ := Multiset.card_eq_succ_iff.mp hT
  exact ⟨a, b, by rw [Multiset.card_eq_zero.mp hU]⟩

theorem card_four {S : Multiset V} (h : S.card = 4) :
    ∃ a b c d, S = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by
  obtain ⟨a, T, rfl, hT⟩ := Multiset.card_eq_succ_iff.mp h
  obtain ⟨b, U, rfl, hU⟩ := Multiset.card_eq_succ_iff.mp hT
  obtain ⟨c, d, rfl⟩ := card_two hU
  exact ⟨a, b, c, d, rfl⟩

theorem not_mem_star_self {G : Edges V} (h : Loopless G) (v : V) :
    v ∉ star G v := fun hv => h v (mem_star.mp hv)

theorem star_cons_left {a b : V} (h : a ≠ b) (G : Edges V) :
    star (s(a,b) ::ₘ G) a = b ::ₘ star G a := by simp [h]

theorem star_cons_right {a b : V} (h : a ≠ b) (G : Edges V) :
    star (s(a,b) ::ₘ G) b = a ::ₘ star G b := by simp [h.symm]

theorem admissible_of_local {G H : Edges V} (h : Admissible G) (hH : Loopless H)
    (hdeg : ∀ v, (star H v).card = 0 ∨ (star H v).card = 2 ∨
      (star H v).card = (star G v).card) : Admissible H := by
  refine ⟨hH, fun v => ?_⟩
  rcases hdeg v with hz | ht | he
  · exact Or.inl hz
  · exact Or.inr (Or.inl ht)
  · rw [he]
    exact h.2 v

-- The budget is a product of vertex weights, indexed by degree and distinct neighbors.
-- A and B are the simple-graph factors; C, D, E and F pay for parallel edges.
noncomputable section

abbrev A : ℝ := (24 : ℝ) ^ (1 / 5 : ℝ)
abbrev B : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
abbrev C : ℝ := Real.sqrt 2
abbrev D : ℝ := 101 / 50
abbrev E : ℝ := 437 / 200
abbrev F : ℝ := 49 / 20

theorem A_pow : A ^ (5 : ℕ) = 24 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 24)]
  norm_num

theorem B_pow : B ^ (3 : ℕ) = 2 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem C_pow : C ^ (2 : ℕ) = 2 := Real.sq_sqrt (by norm_num)

theorem A_lo : (236 / 125 : ℝ) ≤ A := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
  rw [A_pow]
  norm_num

theorem A_hi : A ≤ (189 / 100 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
  rw [A_pow]
  norm_num

theorem B_hi : B ≤ (63 / 50 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [B_pow]
  norm_num

theorem C_lo : (707 / 500 : ℝ) ≤ C := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [C_pow]
  norm_num

theorem C_hi : C ≤ (283 / 200 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [C_pow]
  norm_num

abbrev R : ℝ := C / B
abbrev L : ℝ := 107 / 100
abbrev U : ℝ := 217 / 200
abbrev P : ℝ := 13 / 20
abbrev Q : ℝ := 561 / 500

theorem R_sq : R ^ (2 : ℕ) = B := by
  rw [div_pow, C_pow, div_eq_iff (by positivity : B ^ (2 : ℕ) ≠ 0)]
  rw [mul_comm, ← pow_succ, B_pow]

theorem R_lo : (561 / 500 : ℝ) ≤ R := by
  apply (le_div_iff₀ (by positivity : 0 < B)).2
  linarith [B_hi, C_lo]

def val (n k : ℕ) : ℝ :=
  if n = 2 then (if k = 1 then C else B)
  else if n = 4 then (if k = 1 then F else if k = 2 then E else if k = 3 then D else A)
  else 1

def W (S : Multiset V) : ℝ := val S.card S.toFinset.card

theorem val_pos (n k : ℕ) : 0 < val n k := by
  unfold val
  split_ifs <;> positivity

theorem W_pos (S : Multiset V) : 0 < W S := val_pos _ _
theorem W_nonneg (S : Multiset V) : 0 ≤ W S := (W_pos S).le

@[simp] theorem W_zero : W (0 : Multiset V) = 1 := rfl

theorem W_two_same (a : V) : W (a ::ₘ a ::ₘ 0) = C := by simp [W, val]

theorem W_two_diff {a b : V} (h : a ≠ b) : W (a ::ₘ b ::ₘ 0) = B := by
  simp [W, val, Finset.card_insert_of_notMem, h]

theorem support_cons_le (a : V) (S : Multiset V) :
    S.toFinset.card ≤ (a ::ₘ S).toFinset.card ∧
      (a ::ₘ S).toFinset.card ≤ S.toFinset.card + 1 := by
  rw [Multiset.toFinset_cons]
  exact ⟨Finset.card_le_card (Finset.subset_insert _ _), Finset.card_insert_le _ _⟩

theorem support_cons_pos (a : V) (S : Multiset V) :
    0 < (a ::ₘ S).toFinset.card := Finset.card_pos.mpr ⟨a, by simp⟩

theorem W_add_same {a : V} {S : Multiset V} (ha : a ∉ S) :
    (a ::ₘ a ::ₘ S).toFinset.card = S.toFinset.card + 1 := by
  simp [Multiset.toFinset_cons, Finset.card_insert_of_notMem, ha]

theorem val_four_anti {i j : ℕ} (hi : 0 < i) (hj : j ≤ 4) (hij : i ≤ j) :
    val 4 j ≤ val 4 i := by
  have h_i : i ≤ 4 := by omega
  have h_j : 0 < j := by omega
  interval_cases i <;> interval_cases j <;>
    try omega
  all_goals norm_num [val] <;> linarith only [A_hi]

theorem W_four_bounds {S : Multiset V} (h : S.card = 4) : A ≤ W S ∧ W S ≤ F := by
  have hk := Multiset.toFinset_card_le S
  have hp : 0 < S.toFinset.card := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < S.card by omega)
    exact Finset.card_pos.mpr ⟨a, by simpa using ha⟩
  have h₁ := val_four_anti hp (by decide : 4 ≤ 4) (by omega)
  have h₂ := val_four_anti (by decide : 0 < 1) (show S.toFinset.card ≤ 4 by omega) (by omega)
  simpa [W, h, val] using And.intro h₁ h₂

theorem val_four_step {i j : ℕ} {r : ℝ} (hi : 0 < i) (hj : 0 < j)
    (hi4 : i ≤ 4) (hj4 : j ≤ 4) (hstep : i ≤ j + 1)
    (hr : 1 ≤ r) (hada : D ≤ r * A) (hed : E ≤ r * D)
    (hfe : i = 2 → F ≤ r * E) :
    val 4 j ≤ r * val 4 i := by
  by_cases h : i ≤ j
  · exact (val_four_anti hi hj4 h).trans (le_mul_of_one_le_left (val_pos _ _).le hr)
  have hs : i = j + 1 := by omega
  interval_cases j <;> subst i <;>
    first | omega | simpa [val] using hfe rfl | simpa [val] using hed | simpa [val] using hada

theorem W_change_four {a b : V} {S : Multiset V} {r : ℝ} (h : S.card + 1 = 4)
    (hr : 1 ≤ r) (hada : D ≤ r * A) (hed : E ≤ r * D)
    (hfe : (a ::ₘ S).toFinset.card = 2 → F ≤ r * E) :
    W (b ::ₘ S) ≤ r * W (a ::ₘ S) := by
  have ha := Multiset.toFinset_card_le (a ::ₘ S)
  have hb := Multiset.toFinset_card_le (b ::ₘ S)
  simp only [Multiset.card_cons, h] at ha hb
  have hle := (support_cons_le a S).2
  have hge := (support_cons_le b S).1
  simpa only [W, Multiset.card_cons, h] using
    val_four_step (support_cons_pos a S) (support_cons_pos b S) ha hb (by omega) hr hada hed hfe

theorem W_change {a b : V} {S : Multiset V} (h : S.card + 1 = 2 ∨ S.card + 1 = 4) :
    W (b ::ₘ S) ≤ R * W (a ::ₘ S) := by
  have hR : 1 ≤ R := by linarith [R_lo]
  rcases h with h | h
  · have hBC : B ≤ C := by linarith [B_hi, C_lo]
    have heq : R * B = C := div_mul_cancel₀ _ (by positivity)
    simp only [W, Multiset.card_cons, h, val, if_pos rfl]
    split_ifs <;> first
      | exact le_mul_of_one_le_left (by positivity) hR
      | exact hBC.trans (le_mul_of_one_le_left (by positivity) hR)
      | exact heq.ge
  · have hA := mul_le_mul R_lo A_lo (by norm_num : 0 ≤ (236/125 : ℝ)) (by positivity : 0 ≤ R)
    have hD := mul_le_mul_of_nonneg_right R_lo (show 0 ≤ D by positivity)
    have hE := mul_le_mul_of_nonneg_right R_lo (show 0 ≤ E by positivity)
    exact W_change_four h hR
      ((show D ≤ (561/500 : ℝ) * (236/125) by norm_num).trans hA)
      ((show E ≤ (561/500 : ℝ) * D by norm_num).trans hD)
      (fun _ => (show F ≤ (561/500 : ℝ) * E by norm_num).trans hE)

theorem W_change_refined {a b : V} {S : Multiset V} (h : S.card + 1 = 4)
    (hs : 3 ≤ (a ::ₘ S).toFinset.card) : W (b ::ₘ S) ≤ U * W (a ::ₘ S) :=
  W_change_four h (by norm_num) (by change (101/50 : ℝ) ≤ (217/200 : ℝ) * A; linarith only [A_lo]) (by norm_num)
    (fun hh => by omega)

theorem W_change_simple {a b : V} {S : Multiset V} (h : S.card + 1 = 4)
    (hs : (a ::ₘ S).toFinset.card = 4) : W (b ::ₘ S) ≤ L * A := by
  have hu := (support_cons_le a S).2
  have hv := (support_cons_le b S).1
  have hw := Multiset.toFinset_card_le (b ::ₘ S)
  simp only [Multiset.card_cons, h] at hw
  have hh : (b ::ₘ S).toFinset.card = 3 ∨ (b ::ₘ S).toFinset.card = 4 := by omega
  rcases hh with hh | hh
  · rw [W, hh, Multiset.card_cons, h]
    change (101/50 : ℝ) ≤ (107/100 : ℝ) * A
    linarith only [A_lo]
  · rw [W, hh, Multiset.card_cons, h]
    exact le_mul_of_one_le_left (show 0 ≤ A by positivity) (show 1 ≤ L by norm_num)

theorem W_fresh {b : V} {S : Multiset V} (h : S.card + 1 = 4)
    (hs : (S.toFinset.card + 1) = 4) (hb : b ∉ S) : W (b ::ₘ S) = A := by
  simp [W, h, val, Multiset.toFinset_cons, Finset.card_insert_of_notMem, hb, hs]

theorem W_drop_double {a : V} {S : Multiset V} (h : S.card = 2)
    (ha : a ∉ S) :
    W S ≤ P * W (a ::ₘ a ::ₘ S) ∧ 2 * W S ≤ C * W (a ::ₘ a ::ₘ S) := by
  have hi := W_add_same ha
  obtain ⟨x,y,rfl⟩ := card_two h
  by_cases he : x = y
  · subst y
    have hw : W (a ::ₘ a ::ₘ x ::ₘ x ::ₘ 0) = E := by rw [W, hi]; simp [val]
    rw [W_two_same, hw]
    constructor
    · change C ≤ (13/20 : ℝ) * (437/200)
      linarith only [C_hi]
    · simpa only [mul_comm C E] using
        mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ E by norm_num) (show 0 ≤ C by positivity)
  · have hs : (x ::ₘ y ::ₘ (0 : Multiset V)).toFinset.card = 2 := by
      simp [Finset.card_insert_of_notMem, he]
    have hw : W (a ::ₘ a ::ₘ x ::ₘ y ::ₘ 0) = D := by rw [W, hi, hs]; rfl
    rw [W_two_diff he, hw]
    constructor
    · change B ≤ (13/20 : ℝ) * (101/50)
      linarith only [B_hi]
    · change 2 * B ≤ C * (101/50 : ℝ)
      linarith only [B_hi, C_lo]

theorem W_move_double {a b : V} {S : Multiset V} (h : S.card = 2) (ha : a ∉ S) :
    W (b ::ₘ b ::ₘ S) ≤ Q * W (a ::ₘ a ::ₘ S) := by
  have hi := W_add_same ha
  have hcard : (b ::ₘ b ::ₘ S).card = 4 := by simp [h]
  by_cases hs : S.toFinset.card = 2
  · have hw : W (a ::ₘ a ::ₘ S) = D := by rw [W, hi, hs]; simp [val, h]
    have ht : 2 ≤ (b ::ₘ b ::ₘ S).toFinset.card := by
      have := (support_cons_le b S).1
      have := (support_cons_le b (b ::ₘ S)).1
      omega
    have := Multiset.toFinset_card_le (b ::ₘ b ::ₘ S)
    have hE : W (b ::ₘ b ::ₘ S) ≤ E := by
      simpa [W, hcard, val] using
        val_four_anti (by decide : 0 < 2) (show (b ::ₘ b ::ₘ S).toFinset.card ≤ 4 by omega) ht
    exact hE.trans (hw ▸ by norm_num)
  · have ht : S.toFinset.card = 1 := by
      obtain ⟨x,y,rfl⟩ := card_two h
      by_cases he : x = y
      · simp [he]
      · exact (hs (by simp [Finset.card_insert_of_notMem, he])).elim
    have hw : W (a ::ₘ a ::ₘ S) = E := by rw [W, hi, ht]; simp [val, h]
    exact (W_four_bounds hcard).2.trans (hw ▸ by norm_num)

def budget (G : Edges V) : ℝ := ∏ v, W (star G v)

theorem budget_nonneg (G : Edges V) : 0 ≤ budget G :=
  Finset.prod_nonneg fun _ _ => W_nonneg _

theorem budget_compare {G H : Edges V} {S : Finset V} {r : ℝ}
    (h : ∀ w ∉ S, star H w = star G w)
    (hloc : (∏ w ∈ S, W (star H w)) ≤ r * ∏ w ∈ S, W (star G w)) :
    budget H ≤ r * budget G := by
  have he : (∏ w ∈ Sᶜ, W (star H w)) = ∏ w ∈ Sᶜ, W (star G w) := by
    apply Finset.prod_congr rfl
    intro w hw
    rw [h w (Finset.mem_compl.mp hw)]
  unfold budget
  rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hloc (Finset.prod_nonneg fun _ _ => W_nonneg _)

end

theorem W_atmost_E {S : Multiset V} (h : S.card = 4) (hs : 2 ≤ S.toFinset.card) :
    W S ≤ E := by
  have hb := Multiset.toFinset_card_le S
  rw [W, h]
  exact val_four_anti (by decide : 0 < 2) (by omega) hs

theorem W_atmost_C {S : Multiset V} (h : S.card = 2) : W S ≤ C := by
  unfold W
  rw [h]
  simp only [val, if_true]
  split_ifs
  · exact le_rfl
  · linarith only [B_hi, C_lo]

-- Each surgery removes edges, while preserving degrees outside the displayed vertices.
def Lower (G : Edges V) : Prop :=
  ∀ H : Edges V, H.card < G.card → Admissible H → (balanced H : ℝ) ≤ budget H

theorem single_bound {G H : Edges V} {k : ℕ} {r : ℝ}
    (he : balanced G = k * balanced H) (hb : (balanced H : ℝ) ≤ budget H)
    (hp : budget H ≤ r * budget G) (hr : (k : ℝ) * r ≤ 1) :
    (balanced G : ℝ) ≤ budget G := by
  calc
    (balanced G : ℝ) = (k : ℝ) * balanced H := by exact_mod_cast he
    _ ≤ (k : ℝ) * (r * budget G) := mul_le_mul_of_nonneg_left (hb.trans hp) (by positivity)
    _ = ((k : ℝ) * r) * budget G := by ring
    _ ≤ budget G := by simpa using mul_le_mul_of_nonneg_right hr (budget_nonneg G)

theorem binary_bound {G H I : Edges V} {k l : ℕ} {r s : ℝ}
    (he : balanced G = k * balanced H + l * balanced I)
    (hH : (balanced H : ℝ) ≤ budget H) (hI : (balanced I : ℝ) ≤ budget I)
    (hr : budget H ≤ r * budget G) (hs : budget I ≤ s * budget G)
    (hp : (k : ℝ) * r + (l : ℝ) * s ≤ 1) : (balanced G : ℝ) ≤ budget G := by
  calc
    (balanced G : ℝ) = (k : ℝ) * balanced H + (l : ℝ) * balanced I := by exact_mod_cast he
    _ ≤ (k : ℝ) * (r * budget G) + (l : ℝ) * (s * budget G) :=
      add_le_add (mul_le_mul_of_nonneg_left (hH.trans hr) (by positivity))
        (mul_le_mul_of_nonneg_left (hI.trans hs) (by positivity))
    _ = ((k : ℝ) * r + (l : ℝ) * s) * budget G := by ring
    _ ≤ budget G := by simpa using mul_le_mul_of_nonneg_right hp (budget_nonneg G)

theorem ternary_bound {G H I J : Edges V} {r s t : ℝ}
    (he : 2 * balanced G = balanced H + balanced I + balanced J)
    (hH : (balanced H : ℝ) ≤ budget H) (hI : (balanced I : ℝ) ≤ budget I)
    (hJ : (balanced J : ℝ) ≤ budget J) (hr : budget H ≤ r * budget G)
    (hs : budget I ≤ s * budget G) (ht : budget J ≤ t * budget G) (hp : r + s + t ≤ 2) :
    (balanced G : ℝ) ≤ budget G := by
  have he' : (2 : ℝ) * balanced G = balanced H + balanced I + balanced J := by exact_mod_cast he
  have hh := add_le_add (add_le_add (hH.trans hr) (hI.trans hs)) (hJ.trans ht)
  have hh' := mul_le_mul_of_nonneg_right hp (budget_nonneg G)
  rw [add_mul, add_mul] at hh'
  linarith only [he', hh, hh']

theorem four_of_mem {G : Edges V} (h : ∀ v, (star G v).card = 0 ∨ (star G v).card = 4)
    {v a : V} (ha : a ∈ star G v) : (star G v).card = 4 :=
  (h v).resolve_left fun hn => by simpa [Multiset.card_eq_zero.mp hn] using ha

theorem le_two_distinct {v a b : V} {K : Edges V}
    (hv : Avoids K v) (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,b) ::ₘ K)
    (h : Admissible G) (ih : Lower G) : (balanced G : ℝ) ≤ budget G := by
  subst G
  let H := s(a,b) ::ₘ K
  have hv0 := star_eq_zero hv
  have ha := h.2 a
  have hb := h.2 b
  simp [hva.symm, hvb.symm, hab, hab.symm] at ha hb
  have hK := (loopless_cons.mp (loopless_cons.mp h.1).2).2
  have hh : Admissible H := by
    refine ⟨loopless_cons.mpr ⟨hab, hK⟩, ?_⟩
    intro w
    by_cases hwa : w = a
    · subst w; simpa [H, hab] using ha
    by_cases hwb : w = b
    · subst w; simpa [H, hab.symm] using hb
    by_cases hwv : w = v
    · subst w; simp [H, hva, hvb, hv0]
    · simpa [H, hwa, hwb, hwv] using h.2 w
  have hi := ih H (by simp [H]) hh
  have ha' := W_change (a := v) (b := b) (S := star K a) (by omega)
  have hb' := W_change (a := v) (b := a) (S := star K b) (by omega)
  have hp : budget H ≤ 1 * budget (s(v,a) ::ₘ s(v,b) ::ₘ K) := by
    apply budget_compare (S := {v,a,b})
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [H, hw.1, hw.2.1, hw.2.2]
    · simp [H, Finset.prod_insert, hva, hvb, hab, hva.symm, hvb.symm, hab.symm, hv0, W_two_diff hab]
      rw [show W (a ::ₘ {b}) = B from W_two_diff hab]
      calc
        W (b ::ₘ star K a) * W (a ::ₘ star K b) ≤
            (R * W (v ::ₘ star K a)) * (R * W (v ::ₘ star K b)) :=
          mul_le_mul ha' hb' (W_nonneg _) (mul_nonneg (by positivity) (W_nonneg _))
        _ = B * (W (v ::ₘ star K a) * W (v ::ₘ star K b)) := by rw [← R_sq]; ring
  simpa only [one_mul] using
    single_bound (k := 1) (by simpa only [one_mul] using smooth_two K hv hva hvb) hi hp (by norm_num)

theorem le_two_same {v a : V} {K : Edges V} (hv : Avoids K v) (hva : v ≠ a)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,a) ::ₘ K)
    (h : Admissible G) (ih : Lower G) : (balanced G : ℝ) ≤ budget G := by
  subst G
  have hv0 := star_eq_zero hv
  have ha := h.2 a
  simp only [star_cons_right hva, Multiset.card_cons] at ha
  have hc : (star K a).card = 0 ∨ (star K a).card = 2 := by omega
  have hK := (loopless_cons.mp (loopless_cons.mp h.1).2).2
  have hh : Admissible K := by
    refine ⟨hK, ?_⟩
    intro w
    by_cases hwa : w = a
    · subst w; rcases hc with hc | hc <;> simp [hc]
    by_cases hwv : w = v
    · subst w; simp [hv0]
    · simpa [hwa, hwv] using h.2 w
  have hi := ih K (by simp only [Multiset.card_cons]; omega) hh
  have hp : budget K ≤ (1/2 : ℝ) * budget (s(v,a) ::ₘ s(v,a) ::ₘ K) := by
    apply budget_compare (S := {v,a})
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
    · simp [Finset.prod_insert, hva, hva.symm, hv0, W_two_same]
      rw [show W (a ::ₘ {a}) = C from W_two_same a]
      rcases hc with hc | hc
      · rw [Multiset.card_eq_zero.mp hc, W_two_same, W_zero, ← pow_two, C_pow]
        norm_num
      · have hnv : v ∉ star K a := by
          intro hm
          exact hv _ (mem_star.mp hm) (by simp)
        have hh := (W_drop_double hc hnv).2
        linarith only [hh]
  exact single_bound ((smooth_two K hv hva hva).trans (count_loop a K 0)) hi hp (by norm_num)

theorem le_quad {v a : V} {K : Edges V} (hv : Avoids K v) (hva : v ≠ a)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ K)
    (h : Admissible G) (ih : Lower G) : (balanced G : ℝ) ≤ budget G := by
  subst G
  have hv0 := star_eq_zero hv
  have ha := h.2 a
  simp only [star_cons_right hva, Multiset.card_cons] at ha
  have ha0 : star K a = 0 := Multiset.card_eq_zero.mp (by omega)
  have hK : Loopless K := by simpa [hva] using h.1
  have hh : Admissible K := by
    refine ⟨hK, ?_⟩
    intro w
    by_cases hwa : w = a
    · subst w; simp [ha0]
    by_cases hwv : w = v
    · subst w; simp [hv0]
    · simpa [hwa, hwv] using h.2 w
  have hi := ih K (by simp only [Multiset.card_cons]; omega) hh
  have hm := smooth_four K hv hva hva hva hva
  simp only [count_loop] at hm
  have he : balanced (s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ K) =
      6 * balanced K := by
    dsimp only [balanced] at hm ⊢
    omega
  have hp : budget K ≤ (1/6 : ℝ) * budget (s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ K) := by
    apply budget_compare (S := {v,a})
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
    · norm_num [Finset.prod_insert, hva, hva.symm, hv0, ha0, W, val]
  exact single_bound he hi hp (by norm_num)

theorem le_two_double {v a b : V} {K : Edges V}
    (hv : Avoids K v) (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,b) ::ₘ K)
    (h : Admissible G) (h4 : ∀ w, (star G w).card = 0 ∨ (star G w).card = 4)
    (ih : Lower G) : (balanced G : ℝ) ≤ budget G := by
  subst G
  let I := s(a,b) ::ₘ s(a,b) ::ₘ K
  have hv0 := star_eq_zero hv
  have ha : (star K a).card = 2 := by
    have ha := h4 a
    simp [hva.symm, hab, ← Multiset.card_eq_zero] at ha
    omega
  have hb : (star K b).card = 2 := by
    have hb := h4 b
    simp [hvb.symm, hab.symm, ← Multiset.card_eq_zero] at hb
    omega
  have hna : v ∉ star K a := fun hm => hv _ (mem_star.mp hm) (by simp)
  have hnb : v ∉ star K b := fun hm => hv _ (mem_star.mp hm) (by simp)
  have hK : Loopless K := by simpa [hva, hvb] using h.1
  have hKad : Admissible K := by
    apply admissible_of_local h hK
    intro w
    by_cases wa : w = a
    · subst w; exact Or.inr (Or.inl ha)
    by_cases wb : w = b
    · subst w; exact Or.inr (Or.inl hb)
    by_cases wv : w = v
    · subst w; simp [hv0]
    · simp [wa, wb, wv]
  have hIad : Admissible I := by
    apply admissible_of_local h (by simp [I, hab, hK])
    intro w
    by_cases wa : w = a
    · subst w; simp [I, hva.symm, hab]
    by_cases wb : w = b
    · subst w; simp [I, hvb.symm, hab.symm]
    by_cases wv : w = v
    · subst w; simp [I, hva, hvb, hv0]
    · simp [I, wa, wb, wv]
  have hK' := ih K (by simp only [Multiset.card_cons]; omega) hKad
  have hI' := ih I (by simp only [I, Multiset.card_cons]; omega) hIad
  have hm := smooth_four K hv hva hva hvb hvb
  simp only [count_loop] at hm
  have he : balanced (s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,b) ::ₘ K) =
      2 * balanced K + 1 * balanced I := by
    dsimp only [I, balanced] at hm ⊢
    omega
  have hvw : W (a ::ₘ a ::ₘ b ::ₘ b ::ₘ (0 : Multiset V)) = E := by
    simp [W, val, Finset.card_insert_of_notMem, hab]
  have hk : budget K ≤ (P^2 / E) * budget (s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,b) ::ₘ K) := by
    apply budget_compare (S := {v,a,b})
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2.1, hw.2.2]
    · simp only [Finset.prod_insert (show v ∉ ({a,b} : Finset V) by simp [hva, hvb]),
        Finset.prod_insert (show a ∉ ({b} : Finset V) by simpa using hab), Finset.prod_singleton]
      simp [-Multiset.cons_zero, hva, hvb, hva.symm, hvb.symm, hab, hab.symm, hv0, hvw]
      calc
        _ ≤ (P * W (v ::ₘ v ::ₘ star K a)) * (P * W (v ::ₘ v ::ₘ star K b)) :=
          mul_le_mul (W_drop_double ha hna).1 (W_drop_double hb hnb).1
            (W_nonneg _) (mul_nonneg (by positivity) (W_nonneg _))
        _ = _ := by unfold P E; ring
  have hi : budget I ≤ (Q^2 / E) * budget (s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,b) ::ₘ K) := by
    apply budget_compare (S := {v,a,b})
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [I, hw.1, hw.2.1, hw.2.2]
    · simp only [Finset.prod_insert (show v ∉ ({a,b} : Finset V) by simp [hva, hvb]),
        Finset.prod_insert (show a ∉ ({b} : Finset V) by simpa using hab), Finset.prod_singleton]
      simp [I, -Multiset.cons_zero, hva, hvb, hva.symm, hvb.symm, hab, hab.symm, hv0, hvw]
      calc
        _ ≤ (Q * W (v ::ₘ v ::ₘ star K a)) * (Q * W (v ::ₘ v ::ₘ star K b)) :=
          mul_le_mul (W_move_double ha hna) (W_move_double hb hnb)
            (W_nonneg _) (mul_nonneg (by positivity) (W_nonneg _))
        _ = _ := by unfold Q E; ring
  exact binary_bound he hK' hI' hk hi (by norm_num)

theorem le_one_double {v a b c : V} {K : Edges V}
    (hv : Avoids K v) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ K)
    (h : Admissible G) (h4 : ∀ w, (star G w).card = 0 ∨ (star G w).card = 4)
    (hs : ∀ w, (star G w).card = 4 → 3 ≤ (star G w).toFinset.card)
    (ih : Lower G) : (balanced G : ℝ) ≤ budget G := by
  subst G
  let H := s(b,c) ::ₘ K
  let I := s(a,b) ::ₘ s(a,c) ::ₘ K
  have hv0 := star_eq_zero hv
  have ha : (star K a).card = 2 := by
    have ha := h4 a
    simp [hva.symm, hab, hac, ← Multiset.card_eq_zero] at ha
    omega
  have hb : (star K b).card + 1 = 4 := by
    have hb := h4 b
    simp [hvb.symm, hab.symm, hbc, ← Multiset.card_eq_zero] at hb
    omega
  have hc : (star K c).card + 1 = 4 := by
    have hc := h4 c
    simp [hvc.symm, hac.symm, hbc.symm, ← Multiset.card_eq_zero] at hc
    omega
  have hna : v ∉ star K a := fun hm => hv _ (mem_star.mp hm) (by simp)
  have hsa : (star K a).toFinset.card = 2 := by
    have hh := hs a (by simp [hva.symm, hab, hac, ha])
    have hi : 3 ≤ (v ::ₘ v ::ₘ star K a).toFinset.card := by
      simpa [hva.symm, hab, hac] using hh
    rw [W_add_same hna] at hi
    have := Multiset.toFinset_card_le (star K a)
    omega
  have hsb : 3 ≤ (v ::ₘ star K b).toFinset.card := by
    simpa [hvb.symm, hab.symm, hbc] using hs b (by simp [hvb.symm, hab.symm, hbc, hb])
  have hsc : 3 ≤ (v ::ₘ star K c).toFinset.card := by
    simpa [hvc.symm, hac.symm, hbc.symm] using hs c (by simp [hvc.symm, hac.symm, hbc.symm, hc])
  have hK : Loopless K := by simpa [hva, hvb, hvc] using h.1
  have hHad : Admissible H := by
    apply admissible_of_local h (by simp [H, hbc, hK])
    intro w
    by_cases wa : w = a
    · subst w; simp [H, hab, hac, ha]
    by_cases wb : w = b
    · subst w; simp [H, hvb.symm, hab.symm, hbc]
    by_cases wc : w = c
    · subst w; simp [H, hvc.symm, hac.symm, hbc.symm]
    by_cases wv : w = v
    · subst w; simp [H, hvb, hvc, hv0]
    · simp [H, wa, wb, wc, wv]
  have hIad : Admissible I := by
    apply admissible_of_local h (by simp [I, hab, hac, hK])
    intro w
    by_cases wa : w = a
    · subst w; simp [I, hva.symm, hab, hac]
    by_cases wb : w = b
    · subst w; simp [I, hvb.symm, hab.symm, hbc]
    by_cases wc : w = c
    · subst w; simp [I, hvc.symm, hac.symm, hbc.symm]
    by_cases wv : w = v
    · subst w; simp [I, hva, hvb, hvc, hv0]
    · simp [I, wa, wb, wc, wv]
  have hH' := ih H (by simp only [H, Multiset.card_cons]; omega) hHad
  have hI' := ih I (by simp only [I, Multiset.card_cons]; omega) hIad
  have hm := smooth_four K hv hva hva hvb hvc
  simp only [Multiset.cons_swap s(a,c) s(a,b), count_loop] at hm
  have he : balanced (s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ K) =
      1 * balanced H + 1 * balanced I := by
    dsimp only [H, I, balanced] at hm ⊢
    omega
  have hvw : W (a ::ₘ a ::ₘ b ::ₘ c ::ₘ (0 : Multiset V)) = D := by
    simp [W, val, Finset.card_insert_of_notMem, hab, hac, hbc]
  have haw : W (v ::ₘ v ::ₘ star K a) = D := by
    simp only [W, W_add_same hna, hsa, Multiset.card_cons, ha]
    rfl
  have ha0 : W (star K a) = B := by rw [W, ha, hsa]; rfl
  have haI : W (b ::ₘ c ::ₘ star K a) ≤ E := by
    apply W_atmost_E (by simp [ha])
    have hh : ({b,c} : Finset V) ⊆ (b ::ₘ c ::ₘ star K a).toFinset := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
    simpa [Finset.card_insert_of_notMem, hbc] using Finset.card_le_card hh
  have hhb := W_change_refined (b := c) hb hsb
  have hhc := W_change_refined (b := b) hc hsc
  have hib := W_change_refined (b := a) hb hsb
  have hic := W_change_refined (b := a) hc hsc
  have hprod {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hx' : x ≤ U * W (v ::ₘ star K b)) (hy' : y ≤ U * W (v ::ₘ star K c)) :
      x * y ≤ (U * W (v ::ₘ star K b)) * (U * W (v ::ₘ star K c)) :=
    mul_le_mul hx' hy' hy (mul_nonneg (by positivity) (W_nonneg _))
  have hH : budget H ≤ (U^2 * B / D^2) *
      budget (s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ K) := by
    apply budget_compare (S := {v,a,b,c})
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [H, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    · simp [H, Finset.prod_insert, -Multiset.cons_zero,
        hva, hvb, hvc, hva.symm, hvb.symm, hvc.symm, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
        hv0, hvw, haw, ha0]
      calc
        _ ≤ B * ((U * W (v ::ₘ star K b)) * (U * W (v ::ₘ star K c))) :=
          mul_le_mul_of_nonneg_left (hprod (W_nonneg _) (W_nonneg _) hhb hhc) (by positivity)
        _ = _ := by unfold D U; ring
  have hI : budget I ≤ (U^2 * E / D^2) *
      budget (s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ K) := by
    apply budget_compare (S := {v,a,b,c})
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [I, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    · simp [I, Finset.prod_insert, -Multiset.cons_zero,
        hva, hvb, hvc, hva.symm, hvb.symm, hvc.symm, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
        hv0, hvw, haw]
      calc
        _ ≤ E * ((U * W (v ::ₘ star K b)) * (U * W (v ::ₘ star K c))) :=
          mul_le_mul haI (hprod (W_nonneg _) (W_nonneg _) hib hic)
            (mul_nonneg (W_nonneg _) (W_nonneg _)) (by positivity)
        _ = _ := by unfold D U; ring
  exact binary_bound he hH' hI' hH hI (by
    simp only [Nat.cast_one, one_mul]
    calc
      _ ≤ U^2 * (63/50 : ℝ) / D^2 + U^2 * E / D^2 :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left B_hi (sq_nonneg _)) (sq_nonneg _)) le_rfl
      _ ≤ 1 := by norm_num)


theorem le_triple {v a x y : V} {K : Edges V} (hKv : Avoids K v) (hKa : Avoids K a)
    (hva : v ≠ a) (hvx : v ≠ x) (hvy : v ≠ y) (hax : a ≠ x) (hay : a ≠ y)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,x) ::ₘ s(a,y) ::ₘ K)
    (h : Admissible G) (h4 : ∀ w, (star G w).card = 0 ∨ (star G w).card = 4)
    (ih : Lower G) : (balanced G : ℝ) ≤ budget G := by
  subst G
  have hv0 := star_eq_zero hKv
  have ha0 := star_eq_zero hKa
  have hv : Avoids (s(a,y) ::ₘ K) v := by
    intro e he
    rcases Multiset.mem_cons.mp he with rfl | he
    · simp [Sym2.mem_iff, hva, hvy]
    · exact hKv e he
  have he := smooth_four (s(a,y) ::ₘ K) hv hva hva hva hvx
  simp only [Multiset.cons_swap s(a,x) s(a,a), count_loop] at he
  have hsm := smooth_two K hKa hax hay
  have hcount : balanced (s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,x) ::ₘ s(a,y) ::ₘ K) =
      3 * balanced (s(x,y) ::ₘ K) := by
    dsimp only [balanced] at he hsm ⊢
    omega
  have hK : Loopless K := by simpa [hva, hvx, hay] using h.1
  have hvw : W (a ::ₘ a ::ₘ a ::ₘ x ::ₘ (0 : Multiset V)) = E := by
    simp [W, val, Finset.card_insert_of_notMem, hax]
  have haw : W (v ::ₘ v ::ₘ v ::ₘ y ::ₘ (0 : Multiset V)) = E := by
    simp [W, val, Finset.card_insert_of_notMem, hvy]
  by_cases hxy : x = y
  · subst y
    have hdeg : (star K x).card = 2 := by
      have hdeg := h4 x
      simp [hvx.symm, hax.symm, ← Multiset.card_eq_zero] at hdeg
      omega
    have hKad : Admissible K := by
      apply admissible_of_local h hK
      intro w
      by_cases wv : w = v
      · subst w; simp [hv0]
      by_cases wa : w = a
      · subst w; simp [ha0]
      by_cases wx : w = x
      · subst w; simp [hdeg]
      · simp [wv, wa, wx]
    have hK' := ih K (by simp only [Multiset.card_cons]; omega) hKad
    have hc : balanced (s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,x) ::ₘ s(a,x) ::ₘ K) =
        6 * balanced K := by
      simp only [balanced, count_loop] at hcount ⊢
      omega
    have hP : budget K ≤ (1/6 : ℝ) *
        budget (s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,x) ::ₘ s(a,x) ::ₘ K) := by
      apply budget_compare (S := {v,a,x})
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hw.1, hw.2.1, hw.2.2]
      · simp [Finset.prod_insert, -Multiset.cons_zero, hva, hvx, hax, hva.symm, hvx.symm, hax.symm,
          hv0, ha0, hvw, haw]
        have hh := (W_four_bounds (S := v ::ₘ a ::ₘ star K x) (by simp [hdeg])).1
        have hp : C ≤ (1/6 : ℝ) * (E * (E * A)) := by
          change C ≤ (1/6 : ℝ) * ((437/200) * ((437/200) * A))
          linarith only [C_hi, A_lo]
        rw [one_div] at hp
        exact (W_atmost_C hdeg).trans (hp.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
            (show 0 ≤ E by positivity)) (show 0 ≤ E by positivity)) (show (0 : ℝ) ≤ (6:ℝ)⁻¹ by norm_num)))
    exact single_bound hc hK' hP (by norm_num)
  · let H := s(x,y) ::ₘ K
    have hx : (star K x).card + 1 = 4 := by
      have hd := h4 x
      simp [hvx.symm, hax.symm, hxy, ← Multiset.card_eq_zero] at hd
      omega
    have hy : (star K y).card + 1 = 4 := by
      have hd := h4 y
      simp [hvy.symm, hay.symm, Ne.symm hxy, ← Multiset.card_eq_zero] at hd
      omega
    have hHad : Admissible H := by
      apply admissible_of_local h (by simp [H, hxy, hK])
      intro w
      by_cases wx : w = x
      · subst w; simp [H, hvx.symm, hax.symm, hxy]
      by_cases wy : w = y
      · subst w; simp [H, hvy.symm, hay.symm, Ne.symm hxy]
      by_cases wv : w = v
      · subst w; simp [H, hvx, hvy, hv0]
      by_cases wa : w = a
      · subst w; simp [H, hax, hay, ha0]
      · simp [H, wx, wy, wv, wa]
    have hH' := ih H (by simp only [H, Multiset.card_cons]; omega) hHad
    have hx' := W_change (a := v) (b := y) (S := star K x) (Or.inr hx)
    have hy' := W_change (a := a) (b := x) (S := star K y) (Or.inr hy)
    have hP : budget H ≤ (1/3 : ℝ) *
        budget (s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,x) ::ₘ s(a,y) ::ₘ K) := by
      apply budget_compare (S := {v,a,x,y})
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [H, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
      · simp [H, Finset.prod_insert, -Multiset.cons_zero, hva, hva.symm, hvx, hvx.symm,
          hvy, hvy.symm, hax, hax.symm, hay, hay.symm, hxy, Ne.symm hxy, hv0, ha0, hvw, haw]
        have hs : B ≤ (1/3 : ℝ) * E^2 := by
          change B ≤ (1/3 : ℝ) * (437/200)^2
          linarith only [B_hi]
        calc
          _ ≤ (R * W (v ::ₘ star K x)) * (R * W (a ::ₘ star K y)) :=
            mul_le_mul hx' hy' (W_nonneg _) (mul_nonneg (by positivity) (W_nonneg _))
          _ = B * (W (v ::ₘ star K x) * W (a ::ₘ star K y)) := by rw [← R_sq]; ring
          _ ≤ ((1/3 : ℝ) * E^2) * (W (v ::ₘ star K x) * W (a ::ₘ star K y)) :=
            mul_le_mul_of_nonneg_right hs (mul_nonneg (W_nonneg _) (W_nonneg _))
          _ = _ := by ring
    exact single_bound hcount hH' hP (by norm_num)

noncomputable def fee (K : Edges V) (a b : V) : ℝ := if s(a,b) ∈ K then L else 1

theorem fee_nonneg (K : Edges V) (a b : V) : 0 ≤ fee K a b := by
  unfold fee
  split_ifs <;> norm_num

theorem fee_le (K : Edges V) (a b : V) : fee K a b ≤ L := by
  unfold fee
  split_ifs <;> norm_num

theorem W_match {K : Edges V} {a b v : V}
    (hd : (star K a).card + 1 = 4) (hn : (v ::ₘ star K a).Nodup) :
    W (b ::ₘ star K a) ≤ fee K a b * A := by
  have hs := Multiset.toFinset_card_of_nodup hn
  rw [Multiset.card_cons, hd] at hs
  unfold fee
  split_ifs with he
  · exact W_change_simple hd hs
  · have hs' : (star K a).toFinset.card + 1 = 4 := by
      rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_cons.mp hn).2, hd]
    rw [W_fresh hd hs' (fun hm => he (mem_star.mp hm)), one_mul]

theorem simple_match {v a b c d : V} {K : Edges V}
    (hv : Avoids K v) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ s(v,d) ::ₘ K)
    (h : Admissible G) (h4 : ∀ w, (star G w).card = 0 ∨ (star G w).card = 4)
    (hn : ∀ w, (star G w).Nodup) (ih : Lower G) :
    (balanced (s(a,b) ::ₘ s(c,d) ::ₘ K) : ℝ) ≤ budget (s(a,b) ::ₘ s(c,d) ::ₘ K) ∧
    budget (s(a,b) ::ₘ s(c,d) ::ₘ K) ≤
      (fee K a b ^ 2 * fee K c d ^ 2 / A) * budget G := by
  subst G
  let H := s(a,b) ::ₘ s(c,d) ::ₘ K
  have hv0 := star_eq_zero hv
  have ka := h4 a
  have kb := h4 b
  have kc := h4 c
  have kd := h4 d
  simp [hva.symm, hab, hac, had, ← Multiset.card_eq_zero] at ka
  simp [hvb.symm, hab.symm, hbc, hbd, ← Multiset.card_eq_zero] at kb
  simp [hvc.symm, hac.symm, hbc.symm, hcd, ← Multiset.card_eq_zero] at kc
  simp [hvd.symm, had.symm, hbd.symm, hcd.symm, ← Multiset.card_eq_zero] at kd
  have na : (v ::ₘ star K a).Nodup := by simpa [hva.symm, hab, hac, had] using hn a
  have nb : (v ::ₘ star K b).Nodup := by simpa [hvb.symm, hab.symm, hbc, hbd] using hn b
  have nc : (v ::ₘ star K c).Nodup := by simpa [hvc.symm, hac.symm, hbc.symm, hcd] using hn c
  have nd : (v ::ₘ star K d).Nodup := by simpa [hvd.symm, had.symm, hbd.symm, hcd.symm] using hn d
  have hK : Loopless K := by simpa [hva, hvb, hvc, hvd] using h.1
  have hHad : Admissible H := by
    apply admissible_of_local h (by simp [H, hab, hcd, hK])
    intro w
    by_cases wa : w = a
    · subst w; simp [H, hva.symm, hab, hac, had]
    by_cases wb : w = b
    · subst w; simp [H, hvb.symm, hab.symm, hbc, hbd]
    by_cases wc : w = c
    · subst w; simp [H, hvc.symm, hac.symm, hbc.symm, hcd]
    by_cases wd : w = d
    · subst w; simp [H, hvd.symm, had.symm, hbd.symm, hcd.symm]
    by_cases wv : w = v
    · subst w; simp [H, hva, hvb, hvc, hvd, hv0]
    · simp [H, wa, wb, wc, wd, wv]
  refine ⟨ih H (by simp only [H, Multiset.card_cons]; omega) hHad, ?_⟩
  have hA {M : Multiset V} (hd : M.card = 4) (hn : M.Nodup) : W M = A := by
    rw [W, hd, Multiset.toFinset_card_of_nodup hn, hd]
    rfl
  have hAv : W (a ::ₘ b ::ₘ c ::ₘ d ::ₘ (0 : Multiset V)) = A :=
    hA (by simp) (by simp [hab, hac, had, hbc, hbd, hcd])
  have hAa := hA (M := v ::ₘ star K a) (by simp; omega) na
  have hAb := hA (M := v ::ₘ star K b) (by simp; omega) nb
  have hAc := hA (M := v ::ₘ star K c) (by simp; omega) nc
  have hAd := hA (M := v ::ₘ star K d) (by simp; omega) nd
  have ha := W_match (b := b) (by omega) na
  have hb := W_match (b := a) (by omega) nb
  have hc := W_match (b := d) (by omega) nc
  have hd := W_match (b := c) (by omega) nd
  have hef {x y : V} : fee K y x = fee K x y := by
    unfold fee
    rw [show s(y,x) = s(x,y) from Sym2.eq_swap]
  rw [hef (x := a) (y := b)] at hb
  rw [hef (x := c) (y := d)] at hd
  apply budget_compare (S := {v,a,b,c,d})
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [H, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]
  · simp [Finset.prod_insert, -Multiset.cons_zero, hva, hvb, hvc, hvd,
      hva.symm, hvb.symm, hvc.symm, hvd.symm, hab, hac, had, hbc, hbd, hcd,
      hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, hv0, hAv, hAa, hAb, hAc, hAd]
    calc
      _ ≤ (fee K a b * A) * ((fee K a b * A) * ((fee K c d * A) * (fee K c d * A))) := by
        have hf := mul_nonneg (fee_nonneg K a b) (show 0 ≤ A by positivity)
        have hg := mul_nonneg (fee_nonneg K c d) (show 0 ≤ A by positivity)
        have hcd' := mul_le_mul hc hd (W_nonneg _) hg
        have hbcd := mul_le_mul hb hcd' (mul_nonneg (W_nonneg _) (W_nonneg _)) hf
        exact mul_le_mul ha hbcd (mul_nonneg (W_nonneg _) (mul_nonneg (W_nonneg _) (W_nonneg _))) hf
      _ = _ := by field_simp [show A ≠ 0 by positivity] <;> ring

theorem le_simple_nonedge {v a b c d : V} {K : Edges V}
    (hv : Avoids K v) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hmiss : s(a,b) ∉ K)
    {G : Edges V} (hG : G = s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ s(v,d) ::ₘ K)
    (h : Admissible G) (h4 : ∀ w, (star G w).card = 0 ∨ (star G w).card = 4)
    (hn : ∀ w, (star G w).Nodup) (ih : Lower G) : (balanced G : ℝ) ≤ budget G := by
  have hG₂ : G = s(v,a) ::ₘ s(v,c) ::ₘ s(v,b) ::ₘ s(v,d) ::ₘ K := by
    rw [hG, Multiset.cons_swap s(v,b) s(v,c)]
  have hG₃ : G = s(v,a) ::ₘ s(v,d) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ K := by
    rw [hG, Multiset.cons_swap s(v,c) s(v,d), Multiset.cons_swap s(v,b) s(v,d)]
  obtain ⟨h1, hb1⟩ := simple_match hv hva hvb hvc hvd hab hac had hbc hbd hcd hG h h4 hn ih
  obtain ⟨h2, hb2⟩ := simple_match hv hva hvc hvb hvd hac hab had hbc.symm hcd hbd hG₂ h h4 hn ih
  obtain ⟨h3, hb3⟩ := simple_match hv hva hvd hvb hvc had hab hac hbd.symm hcd.symm hbc hG₃ h h4 hn ih
  have hfee {x y : V} : fee K x y ^ 2 ≤ L^2 := pow_le_pow_left₀ (fee_nonneg _ _ _) (fee_le _ _ _) 2
  have hpos : 0 < A := by positivity
  have hcoeff₁ : fee K a b ^ 2 * fee K c d ^ 2 / A ≤ L^2 / A := by
    simpa [fee, hmiss] using div_le_div_of_nonneg_right (hfee (x := c) (y := d)) hpos.le
  have hcoeff {x y z t : V} : fee K x y ^ 2 * fee K z t ^ 2 / A ≤ L^4 / A := by
    apply div_le_div_of_nonneg_right _ hpos.le
    calc
      _ ≤ L^2 * L^2 := mul_le_mul hfee hfee (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h1' := hb1.trans (mul_le_mul_of_nonneg_right hcoeff₁ (budget_nonneg G))
  have h2' := hb2.trans (mul_le_mul_of_nonneg_right hcoeff (budget_nonneg G))
  have h3' := hb3.trans (mul_le_mul_of_nonneg_right hcoeff (budget_nonneg G))
  apply ternary_bound (hG.symm ▸ smooth_four K hv hva hvb hvc hvd) h1 h2 h3 h1' h2' h3'
  rw [← add_div, ← add_div, div_le_iff₀ hpos]
  change (107/100 : ℝ)^2 + (107/100 : ℝ)^4 + (107/100 : ℝ)^4 ≤ 2 * A
  linarith only [A_lo]

-- Relabeling and separation give the closed-clique case of the induction.
theorem count_map_emb {U : Type} [Fintype U] [DecidableEq U] (f : U ↪ V) (G : Edges U)
    (x : V → ℤ) (hx : ∀ v, (∀ u, f u ≠ v) → x v = 0) :
    count (G.map (Sym2.map f)) x = count G (fun u => x (f u)) := by
  induction G using Multiset.induction_on generalizing x with
  | empty =>
    simp only [Multiset.map_zero, count_zero]
    congr 1
    apply propext
    refine ⟨fun h u => h (f u), fun h v => ?_⟩
    by_cases hv : ∃ u, f u = v
    · obtain ⟨u,rfl⟩ := hv
      exact h u
    · exact hx v fun u hu => hv ⟨u,hu⟩
  | cons e G ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hs (p q : U) (v : V) (hv : ∀ u, f u ≠ v) :
          (x + flow (f p) (f q)) v = 0 := by
        simp [flow, unit, Pi.add_apply, Ne.symm (hv p), Ne.symm (hv q), hx v hv]
      have he (p q : U) : (fun u => (x + flow (f p) (f q)) (f u)) =
          (fun u => x (f u)) + flow p q := by
        funext u
        simp [flow, unit, f.injective.eq_iff]
      simp only [Multiset.map_cons, Sym2.map_mk, count_cons]
      rw [ih _ (hs a b), ih _ (hs b a), he, he]

theorem balanced_map_emb {U : Type} [Fintype U] [DecidableEq U] (f : U ↪ V) (G : Edges U) :
    balanced (G.map (Sym2.map f)) = balanced G :=
  count_map_emb f G 0 (by simp)

def Inside (G : Edges V) (S : Finset V) : Prop :=
  ∀ e ∈ G, ∀ v ∈ e, v ∈ S

theorem count_separated (G H : Edges V) (S : Finset V) (hG : Inside G S)
    (hH : ∀ v ∈ S, Avoids H v) (x : V → ℤ) :
    count (G + H) x = count G (fun v => if v ∈ S then x v else 0) *
      count H (fun v => if v ∈ S then 0 else x v) := by
  induction G using Multiset.induction_on generalizing x with
  | empty =>
    by_cases hx : ∀ v ∈ S, x v = 0
    · have hl : ∀ v, (if v ∈ S then x v else 0) = 0 := by
        intro v
        split_ifs with hv
        · exact hx v hv
        · rfl
      have hr : (fun v => if v ∈ S then 0 else x v) = x := by
        funext v
        split_ifs with hv
        · exact (hx v hv).symm
        · rfl
      simp [count_zero, hl, hr]
    · push Not at hx
      obtain ⟨v,hv,hz⟩ := hx
      have hn : ¬ ∀ w, (if w ∈ S then x w else 0) = 0 := fun hh => hz (by simpa [hv] using hh v)
      rw [Multiset.zero_add, count_eq_zero_of_avoids (hH v hv) hz, count_zero, if_neg hn, zero_mul]
  | cons e G ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ha : a ∈ S := hG _ (Multiset.mem_cons_self _ _) a (by simp)
      have hb : b ∈ S := hG _ (Multiset.mem_cons_self _ _) b (by simp)
      have hG' : Inside G S := fun _ he => hG _ (Multiset.mem_cons_of_mem he)
      have eqs (p q : V) (hp : p ∈ S) (hq : q ∈ S) :
          (fun v => if v ∈ S then (x + flow p q) v else 0) =
          (fun v => if v ∈ S then x v else 0) + flow p q ∧
          (fun v => if v ∈ S then 0 else (x + flow p q) v) =
          (fun v => if v ∈ S then 0 else x v) := by
        constructor <;> funext v <;> by_cases hv : v ∈ S
        · simp [hv]
        · have h₁ : v ≠ p := fun he => hv (he.symm ▸ hp)
          have h₂ : v ≠ q := fun he => hv (he.symm ▸ hq)
          simp [hv, flow, unit, h₁, h₂]
        · simp [hv]
        · have h₁ : v ≠ p := fun he => hv (he.symm ▸ hp)
          have h₂ : v ≠ q := fun he => hv (he.symm ▸ hq)
          simp [hv, flow, unit, h₁, h₂]
      simp only [Multiset.cons_add, count_cons]
      rw [ih hG' _, ih hG' _, (eqs a b ha hb).1, (eqs a b ha hb).2,
        (eqs b a hb ha).1, (eqs b a hb ha).2, Nat.add_mul]

theorem balanced_separated {G H : Edges V} {S : Finset V} (hG : Inside G S)
    (hH : ∀ v ∈ S, Avoids H v) : balanced (G + H) = balanced G * balanced H := by
  have h := count_separated G H S hG hH 0
  have h₁ : (fun v : V => if v ∈ S then (0 : V → ℤ) v else 0) = 0 := by ext v; simp
  have h₂ : (fun v : V => if v ∈ S then 0 else (0 : V → ℤ) v) = 0 := by ext v; simp
  rw [h₁, h₂] at h
  exact h

def K3 : Edges (Fin 3) := s(0,1) ::ₘ s(0,2) ::ₘ s(1,2) ::ₘ 0

def K5 : Edges (Fin 5) :=
  s(0,1) ::ₘ s(0,2) ::ₘ s(0,3) ::ₘ s(0,4) ::ₘ s(1,2) ::ₘ
  s(1,3) ::ₘ s(1,4) ::ₘ s(2,3) ::ₘ s(2,4) ::ₘ s(3,4) ::ₘ 0

theorem K3_bal : balanced K3 = 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem K5_bal : balanced K5 = 24 := by decide +kernel

theorem K3_nodup : K3.Nodup := by decide +kernel

theorem K5_nodup : K5.Nodup := by decide +kernel

theorem K3_mem (a b : Fin 3) : s(a,b) ∈ K3 ↔ a ≠ b := by
  revert a b
  decide +kernel

theorem K5_mem (a b : Fin 5) : s(a,b) ∈ K5 ↔ a ≠ b := by
  revert a b
  decide +kernel

theorem star_nodup {G : Edges V} (h : Loopless G) (hn : G.Nodup) (v : V) :
    (star G v).Nodup := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, hG⟩ := loopless_cons.mp h
      obtain ⟨he, hn⟩ := Multiset.nodup_cons.mp hn
      have hi := ih hG hn
      by_cases ha : v = a
      · subst a; simp [hab, he, hi]
      by_cases hb : v = b
      · subst b
        have he' : s(v,a) ∉ G := by rwa [show s(v,a) = s(a,v) from Sym2.eq_swap]
        simp [ha, he', hi]
      · simp [ha, hb, hi]

theorem le_clique {G : Edges V} {S : Finset V} (hs : S.card = 5)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ G)
    (h : Admissible G) (hn : ∀ w, (star G w).Nodup) (ih : Lower G) :
    (balanced G : ℝ) ≤ budget G := by
  let e := (Finset.equivFinOfCardEq hs).symm
  let f : Fin 5 ↪ V := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let K := K5.map (Sym2.map f)
  have hmem (a b : V) : s(a,b) ∈ K ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
    constructor
    · intro hm
      obtain ⟨z,hz,hz'⟩ := Multiset.mem_map.mp hm
      induction z using Sym2.inductionOn with
      | _ x y =>
        have hn := (K5_mem x y).mp hz
        rcases Sym2.eq_iff.mp hz' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨(e x).2, (e y).2, fun he => hn (f.injective he)⟩
        · exact ⟨(e y).2, (e x).2, fun he => hn (f.injective he.symm)⟩
    · rintro ⟨ha,hb,hab⟩
      obtain ⟨x,hx⟩ := e.surjective ⟨a,ha⟩
      obtain ⟨y,hy⟩ := e.surjective ⟨b,hb⟩
      have hx' : f x = a := congrArg Subtype.val hx
      have hy' : f y = b := congrArg Subtype.val hy
      refine Multiset.mem_map.mpr ⟨s(x,y), (K5_mem x y).mpr ?_, ?_⟩
      · intro he; exact hab (hx'.symm.trans ((congrArg f he).trans hy'))
      · simp [hx',hy']
  have hloop : Loopless K := fun w hm => (hmem w w).mp hm |>.2.2 rfl
  have hnK : K.Nodup := by
    apply Multiset.Nodup.map _ K5_nodup
    intro z t he
    induction z using Sym2.inductionOn with
    | _ a b =>
      induction t using Sym2.inductionOn with
      | _ c d =>
        exact Sym2.eq_iff.mpr ((Sym2.eq_iff.mp he).imp
          (fun h => ⟨f.injective h.1, f.injective h.2⟩)
          (fun h => ⟨f.injective h.1, f.injective h.2⟩))
  have hKG : K ≤ G := by
    apply (Multiset.le_iff_subset hnK).2
    intro z hz
    induction z using Sym2.inductionOn with
    | _ a b => obtain ⟨ha,hb,hab⟩ := (hmem a b).mp hz; exact hc a ha b hb hab
  let H := G - K
  have hg : G = K + H := by rw [add_comm]; exact (Multiset.sub_add_cancel hKG).symm
  have hH (w : V) : star G w = star K w + star H w := by conv_lhs => rw [hg]; rw [star_add]
  have hK4 (w : V) (hw : w ∈ S) : (star K w).card = 4 := by
    have heq : (star K w).toFinset = S.erase w := by
      ext a
      simp [hmem, hw, and_comm, ne_comm]
    rw [← Multiset.toFinset_card_of_nodup (star_nodup hloop hnK w),
      heq, Finset.card_erase_of_mem hw, hs]
  have hH0 (w : V) (hw : w ∈ S) : star H w = 0 := by
    have hh := h.2 w
    rw [hH, Multiset.card_add, hK4 _ hw] at hh
    exact Multiset.card_eq_zero.mp (by omega)
  have hOut (w : V) (hw : w ∉ S) : star H w = star G w := by
    have h0 : star K w = 0 := Multiset.eq_zero_of_forall_notMem
      fun a ha => hw ((hmem w a).mp (mem_star.mp ha)).1
    rw [hH, h0, zero_add]
  have hHloop : Loopless H := fun w hw => h.1 w (Multiset.mem_of_le (Multiset.sub_le_self G K) hw)
  have hHad : Admissible H := by
    refine ⟨hHloop, fun w => ?_⟩
    by_cases hw : w ∈ S
    · simp [hH0 w hw]
    · rw [hOut w hw]; exact h.2 w
  have hlt : H.card < G.card := by
    have hGcard : G.card = K.card + H.card := by rw [hg, Multiset.card_add]
    have hKcard : K.card = 10 := by simp [K, K5]
    omega
  have hInside : Inside K S := by
    intro z hz w hw
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hw
    exact ((hmem w b).mp hz).1
  have hCnt : balanced G = 24 * balanced H := by
    rw [hg, balanced_separated hInside (fun w hw => avoids_of_star_eq_zero (hH0 w hw))]
    exact congrArg (· * balanced H) ((balanced_map_emb f K5).trans K5_bal)
  have hBound : budget H ≤ (1/24 : ℝ) * budget G := by
    apply budget_compare hOut
    have ht (w : V) (hw : w ∈ S) : W (star G w) = A := by
      have hg4 : (star G w).card = 4 := by rw [hH, hH0 w hw, add_zero, hK4 w hw]
      rw [W, Multiset.toFinset_card_of_nodup (hn w), hg4]
      rfl
    have hp₁ : (∏ w ∈ S, W (star H w)) = 1 := by
      apply Finset.prod_eq_one
      intro w hw
      simp [hH0 w hw]
    have hp₂ : (∏ w ∈ S, W (star G w)) = A ^ (5 : ℕ) := by
      calc
        _ = ∏ _w ∈ S, A := Finset.prod_congr rfl ht
        _ = _ := by rw [Finset.prod_const, hs]
    rw [hp₁, hp₂, A_pow]
    norm_num
  exact single_bound hCnt (ih H hlt hHad) hBound (by norm_num)

inductive ShapeFour (S : Multiset V) : Prop
  | quad (a : V) (h : S = a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0)
  | triple (a b : V) (hab : a ≠ b) (h : S = a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0)
  | two (a b : V) (hab : a ≠ b) (h : S = a ::ₘ a ::ₘ b ::ₘ b ::ₘ 0)
  | one (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (h : S = a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0)
  | simple (h : S.Nodup)

theorem shape_four {S : Multiset V} (h : S.card = 4) : ShapeFour S := by
  classical
  by_cases hn : S.Nodup
  · exact .simple hn
  have ex : ∃ a, 1 < S.count a := by
    by_contra! ha
    exact hn (Multiset.nodup_iff_count_le_one.mpr ha)
  obtain ⟨a,ha⟩ := ex
  let T := S.erase a
  have ht : a ::ₘ T = S := Multiset.cons_erase (Multiset.count_pos.mp (by omega))
  have hta : a ∈ T := by
    apply Multiset.count_pos.mp
    dsimp [T]
    rw [Multiset.count_erase_self]
    omega
  have hu : a ::ₘ T.erase a = T := Multiset.cons_erase hta
  have hcard : (T.erase a).card = 2 := by
    rw [← ht, ← hu, Multiset.card_cons, Multiset.card_cons] at h
    omega
  obtain ⟨b,c,hbc⟩ := card_two hcard
  have he : S = a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0 := by rw [← ht, ← hu, hbc]
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c; exact .quad a he
    · exact .triple a c hac he
  by_cases hac : a = c
  · subst c
    exact .triple a b hab (he.trans (by rw [Multiset.cons_swap b a 0]))
  by_cases hbc : b = c
  · subst c; exact .two a b hab he
  · exact .one a b c hab hac hbc he

theorem cut_loopless {G : Edges V} (h : Loopless G) (v : V) : Loopless (cut G v) :=
  fun w hw => h w (Multiset.mem_filter.mp hw).1

theorem avoids_cut_of {G : Edges V} {v : V} (h : Avoids G v) (w : V) :
    Avoids (cut G w) v := fun _ he => h _ (Multiset.mem_filter.mp he).1

-- The smoothing method is adapted from Srimani, Verstraëte and Yang, arXiv:2611.29726.
-- Remove degree two first, then process the degree-four patterns by decreasing multiplicity.
theorem induction_step (G : Edges V) (h : Admissible G) (ih : Lower G) :
    (balanced G : ℝ) ≤ budget G := by
  have hnself (v : V) := not_mem_star_self h.1 v
  by_cases h2 : ∃ v, (star G v).card = 2
  · obtain ⟨v,hv⟩ := h2
    obtain ⟨a,b,hs⟩ := card_two hv
    have hx : v ≠ a ∧ v ≠ b := by simpa [hs] using hnself v
    have hg : G = s(v,a) ::ₘ s(v,b) ::ₘ cut G v := by
      simpa only [hs, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add] using
        decompose G v h.1
    by_cases hab : a = b
    · subst b; exact le_two_same (avoids_cut G v) hx.1 hg h ih
    · exact le_two_distinct (avoids_cut G v) hx.1 hx.2 hab hg h ih
  have h4 (v : V) : (star G v).card = 0 ∨ (star G v).card = 4 := by
    rcases h.2 v with hv | hv | hv
    · exact Or.inl hv
    · exact (h2 ⟨v,hv⟩).elim
    · exact Or.inr hv
  by_cases hq : ∃ v a, star G v = a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0
  · obtain ⟨v,a,hs⟩ := hq
    have hva : v ≠ a := by simpa [hs] using hnself v
    have hg : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ cut G v := by
      simpa only [hs, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add] using
        decompose G v h.1
    exact le_quad (avoids_cut G v) hva hg h ih
  by_cases ht : ∃ v a x, a ≠ x ∧ star G v = a ::ₘ a ::ₘ a ::ₘ x ::ₘ 0
  · obtain ⟨v,a,x,hax,hs⟩ := ht
    have hx : v ≠ a ∧ v ≠ x := by simpa [hs] using hnself v
    let J := cut G v
    have hg : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,a) ::ₘ s(v,x) ::ₘ J := by
      simpa only [J, hs, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add] using
        decompose G v h.1
    have hJ : (star J a).card = 1 := by
      have hj := h4 a
      rw [hg] at hj
      simp [hx.1.symm, hax, ← Multiset.card_eq_zero] at hj
      omega
    obtain ⟨y,T,hy,ht0⟩ := Multiset.card_eq_succ_iff.mp hJ
    rw [Multiset.card_eq_zero.mp ht0] at hy
    have hay : a ≠ y := by
      have hn : a ∉ star J a := not_mem_star_self (cut_loopless h.1 v) a
      rw [← hy] at hn
      simpa using hn
    have hvy : v ≠ y := by
      intro hvy
      subst y
      exact avoids_cut G v _ (mem_star.mp (hy ▸ Multiset.mem_cons_self _ _)) (by simp)
    have hj : J = s(a,y) ::ₘ cut J a := by
      simpa only [← hy, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add] using
        decompose J a (cut_loopless h.1 v)
    exact le_triple (avoids_cut_of (avoids_cut G v) a) (avoids_cut J a) hx.1 hx.2 hvy hax hay
      (hg.trans (by rw [hj])) h h4 ih
  by_cases hd : ∃ v a b, a ≠ b ∧ star G v = a ::ₘ a ::ₘ b ::ₘ b ::ₘ 0
  · obtain ⟨v,a,b,hab,hs⟩ := hd
    have hx : v ≠ a ∧ v ≠ b := by simpa [hs] using hnself v
    have hg : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,b) ::ₘ cut G v := by
      simpa only [hs, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add] using
        decompose G v h.1
    exact le_two_double (avoids_cut G v) hx.1 hx.2 hab hg h h4 ih
  by_cases ho : ∃ v a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ star G v = a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0
  · obtain ⟨v,a,b,c,hab,hac,hbc,hs⟩ := ho
    have hx : v ≠ a ∧ v ≠ b ∧ v ≠ c := by simpa [hs, not_or] using hnself v
    have hsup (w : V) (hw : (star G w).card = 4) : 3 ≤ (star G w).toFinset.card := by
      cases shape_four hw with
      | quad a ha => exact (hq ⟨w,a,ha⟩).elim
      | triple a b hab hb => exact (ht ⟨w,a,b,hab,hb⟩).elim
      | two a b hab hb => exact (hd ⟨w,a,b,hab,hb⟩).elim
      | one a b c hab hac hbc hh => simp [hh, Finset.card_insert_of_notMem, hab, hac, hbc]
      | simple hn => simp [Multiset.toFinset_card_of_nodup hn, hw]
    have hg : G = s(v,a) ::ₘ s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ cut G v := by
      simpa only [hs, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add] using
        decompose G v h.1
    exact le_one_double (avoids_cut G v) hx.1 hx.2.1 hx.2.2 hab hac hbc hg h h4 hsup ih
  have hN (w : V) : (star G w).Nodup := by
    rcases h4 w with hw | hw
    · simp [Multiset.card_eq_zero.mp hw]
    cases shape_four hw with
    | quad a ha => exact (hq ⟨w,a,ha⟩).elim
    | triple a b hab hb => exact (ht ⟨w,a,b,hab,hb⟩).elim
    | two a b hab hb => exact (hd ⟨w,a,b,hab,hb⟩).elim
    | one a b c hab hac hbc hh => exact (ho ⟨w,a,b,c,hab,hac,hbc,hh⟩).elim
    | simple hn => exact hn
  by_cases hG0 : G = 0
  · subst G
    simp [balanced, budget]
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (by
    apply Nat.pos_of_ne_zero
    exact fun h0 => hG0 (Multiset.card_eq_zero.mp h0))
  obtain ⟨v,w,rfl⟩ : ∃ v w, s(v,w) = e := by
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,rfl⟩
  have hv4 := four_of_mem h4 (mem_star.mpr he)
  let S := insert v (star G v).toFinset
  have hs5 : S.card = 5 := by
    change (insert v (star G v).toFinset).card = 5
    rw [Finset.card_insert_of_notMem (by simpa using hnself v),
      Multiset.toFinset_card_of_nodup (hN v), hv4]
  by_cases hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ G
  · exact le_clique hs5 hc h hN ih
  push Not at hc
  obtain ⟨a,ha,b,hb,hab,hm⟩ := hc
  have ha' : a ∈ star G v := by
    rcases Finset.mem_insert.mp ha with hav | ha
    · subst a
      exact (hm (mem_star.mp (by simpa [S, hab.symm] using hb))).elim
    · exact Multiset.mem_toFinset.mp ha
  have hb' : b ∈ star G v := by
    rcases Finset.mem_insert.mp hb with hbv | hb
    · subst b
      have he := mem_star.mp (show a ∈ star G v from ha')
      exact (hm (by simpa only [show s(a,v) = s(v,a) from Sym2.eq_swap] using he)).elim
    · exact Multiset.mem_toFinset.mp hb
  let T := (star G v).erase a
  have hT : a ::ₘ T = star G v := Multiset.cons_erase ha'
  have hbT : b ∈ T := by simpa [← hT, hab.symm] using hb'
  have hU : b ::ₘ T.erase b = T := Multiset.cons_erase hbT
  have hu2 : (T.erase b).card = 2 := by
    rw [← hT, ← hU, Multiset.card_cons, Multiset.card_cons] at hv4
    omega
  obtain ⟨c,d,hu⟩ := card_two hu2
  have hh : star G v = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by rw [← hT, ← hU, hu]
  have hx : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d := by simpa [hh, not_or] using hnself v
  have hne : (a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    have hnv := hN v
    simp [hh, Multiset.nodup_cons, not_or, hab] at hnv
    tauto
  have hg : G = s(v,a) ::ₘ s(v,b) ::ₘ s(v,c) ::ₘ s(v,d) ::ₘ cut G v := by
    simpa only [hh, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add] using
      decompose G v h.1
  exact le_simple_nonedge (avoids_cut G v) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    hab hne.1.1 hne.1.2 hne.2.1.1 hne.2.1.2 hne.2.2
    (fun hm' => hm (Multiset.mem_filter.mp hm').1) hg h h4 hN ih

theorem global_bound (G : Edges V) : Admissible G → (balanced G : ℝ) ≤ budget G := by
  induction eq : G.card using Nat.strong_induction_on generalizing G with
  | h k ih =>
    intro h
    apply induction_step G h
    intro H hlt hH
    exact ih H.card (eq ▸ hlt) H rfl hH

-- Order the endpoints only to encode each undirected edge orientation by one Bool.
section Ordered

variable [LinearOrder V]

def sortedPair : Sym2 V → V × V :=
  Sym2.lift ⟨fun a b => (min a b, max a b), fun a b => by
    change (min a b, max a b) = (min b a, max b a)
    rw [min_comm a b, max_comm a b]⟩

@[simp] theorem sortedPair_mk (a b : V) : sortedPair s(a,b) = (min a b, max a b) := rfl

theorem sortedPair_roundtrip (e : Sym2 V) : s((sortedPair e).1, (sortedPair e).2) = e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]

def signed (e : Sym2 V) (b : Bool) : V → ℤ :=
  if b then flow (sortedPair e).1 (sortedPair e).2 else flow (sortedPair e).2 (sortedPair e).1

def choiceSum (T : Finset (Sym2 V)) (f : (↑T : Type) → Bool) : V → ℤ :=
  ∑ i : (↑T : Type), signed i.1 (f i)

abbrev Pick (T : Finset (Sym2 V)) (x : V → ℤ) :=
  {f : (↑T : Type) → Bool // x + choiceSum T f = 0}

def boolPartition {α : Type} (P : Bool → α → Prop) :
    {p : Bool × α // P p.1 p.2} ≃ ({a // P true a} ⊕ {a // P false a}) where
  toFun
    | ⟨(true,a),h⟩ => Sum.inl ⟨a,h⟩
    | ⟨(false,a),h⟩ => Sum.inr ⟨a,h⟩
  invFun
    | Sum.inl ⟨a,h⟩ => ⟨(true,a),h⟩
    | Sum.inr ⟨a,h⟩ => ⟨(false,a),h⟩
  left_inv := by rintro ⟨⟨a,b⟩,h⟩; cases a <;> rfl
  right_inv := by rintro (⟨a,h⟩ | ⟨a,h⟩) <;> rfl

theorem count_pick (T : Finset (Sym2 V)) (x : V → ℤ) :
    count T.val x = Nat.card (Pick T x) := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    have hsum (f : (↑(∅ : Finset (Sym2 V)) : Type) → Bool) : choiceSum ∅ f = 0 := by
      unfold choiceSum
      exact Finset.sum_empty
    have hzero : (∀ v, x v = 0) ↔ x = 0 := ⟨fun h => funext h, fun h v => by simp [h]⟩
    by_cases hx : x = 0
    · letI : Nonempty (Pick ∅ x) := ⟨⟨fun _ => false, by rw [hx, hsum, add_zero]⟩⟩
      letI : Subsingleton (Pick ∅ x) := ⟨fun f g => Subtype.ext (funext fun i =>
        (Finset.notMem_empty _ i.2).elim)⟩
      rw [Nat.card_unique]
      simp [count_zero, hzero, hx]
    · letI : IsEmpty (Pick ∅ x) := ⟨fun f => hx (by simpa only [hsum, add_zero] using f.2)⟩
      simp [count_zero, hzero, hx]
  | @insert e T he ih =>
    let ee := Finset.subtypeInsertEquivOption he
    let eqv : ((↑(insert e T) : Type) → Bool) ≃ (Bool × ((↑T : Type) → Bool)) :=
      (Equiv.arrowCongr ee (Equiv.refl Bool)).trans Equiv.piOptionEquivProd
    have hsum (f : (↑(insert e T) : Type) → Bool) :
        choiceSum (insert e T) f = signed e (eqv f).1 + choiceSum T (eqv f).2 := by
      unfold choiceSum
      calc
        _ = ∑ i : Option (↑T : Type), signed (ee.symm i).1 (f (ee.symm i)) :=
          Fintype.sum_equiv ee _ _ (by intro i; rw [Equiv.symm_apply_apply])
        _ = _ := by rw [Fintype.sum_option]; rfl
    let P (b : Bool) (f : (↑T : Type) → Bool) := (x + signed e b) + choiceSum T f = 0
    let eqp : Pick (insert e T) x ≃ (Pick T (x + signed e true) ⊕ Pick T (x + signed e false)) :=
      (eqv.subtypeEquiv (q := fun p => P p.1 p.2) (fun f => by
        change x + choiceSum (insert e T) f = 0 ↔ _
        rw [hsum, ← add_assoc])).trans (boolPartition P)
    rw [Nat.card_congr eqp, Nat.card_sum, ← ih, ← ih, Finset.insert_val_of_notMem he]
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases le_total a b with h | h
      · simp [count_cons, signed, min_eq_left h, max_eq_right h]
      · simp [count_cons, signed, min_eq_right h, max_eq_left h, Nat.add_comm]

def Dir (T : Finset (Sym2 V)) (f : (↑T : Type) → Bool) (a b : V) : Bool :=
  if h : s(a,b) ∈ T then
    if a < b then f ⟨s(a,b),h⟩ else !(f ⟨s(a,b),h⟩)
  else false

def Raw (T : Finset (Sym2 V)) (D : V → V → Bool) : Prop :=
  ∀ a b, D a b = true ↔ s(a,b) ∈ T ∧ D b a = false

def readDir {T : Finset (Sym2 V)} (D : V → V → Bool) (i : (↑T : Type)) : Bool :=
  D (sortedPair i.1).1 (sortedPair i.1).2

theorem dir_swap {T : Finset (Sym2 V)} (f : (↑T : Type) → Bool) {a b : V}
    (hne : a ≠ b) (h : s(a,b) ∈ T) : Dir T f b a = !(Dir T f a b) := by
  have h' : s(b,a) ∈ T := (show s(a,b) = s(b,a) from Sym2.eq_swap) ▸ h
  have hs : (⟨s(b,a),h'⟩ : (↑T : Type)) = ⟨s(a,b),h⟩ := Subtype.ext Sym2.eq_swap
  rcases lt_or_gt_of_ne hne with hab | hba
  · simp [Dir, h, h', hs, hab, hab.asymm]
  · simp [Dir, h, h', hs, hba, hba.asymm]

theorem raw_dir {T : Finset (Sym2 V)} (hT : Loopless T.val) (f : (↑T : Type) → Bool) :
    Raw T (Dir T f) := by
  intro a b
  by_cases h : s(a,b) ∈ T
  · have hne : a ≠ b := fun e => hT a (by simpa [← e] using h)
    rw [dir_swap f hne h]
    cases Dir T f a b <;> simp [h]
  · simp [Dir, h]

theorem read_Dir {T : Finset (Sym2 V)} (hT : Loopless T.val) (f : (↑T : Type) → Bool) :
    (fun i => readDir (Dir T f) i) = f := by
  funext i
  have hp := sortedPair_roundtrip i.1
  have hlt : (sortedPair i.1).1 < (sortedPair i.1).2 := by
    obtain ⟨z,hz⟩ := i
    change (sortedPair z).1 < (sortedPair z).2
    induction z using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := fun h => hT a (by simpa [← h] using hz)
      rcases lt_or_gt_of_ne hab with ha | hb
      · simp [min_eq_left ha.le, max_eq_right ha.le, ha]
      · simp [min_eq_right hb.le, max_eq_left hb.le, hb]
  simp [readDir, Dir, hp, hlt, i.2]

theorem dir_read {T : Finset (Sym2 V)} (hT : Loopless T.val) {D : V → V → Bool}
    (hD : Raw T D) : Dir T (fun i => readDir D i) = D := by
  funext a b
  by_cases h : s(a,b) ∈ T
  · have hn : a ≠ b := fun e => hT a (by simpa [← e] using h)
    rcases lt_or_gt_of_ne hn with hab | hba
    · simp [Dir, readDir, h, hab, min_eq_left hab.le, max_eq_right hab.le]
    · have hd := hD a b
      simp only [h, true_and] at hd
      cases h₁ : D a b <;> cases h₂ : D b a <;>
        simp_all [Dir, readDir, hba.asymm, min_eq_right hba.le, max_eq_left hba.le]
  · have hfalse : D a b = false := by
      cases hb : D a b
      · rfl
      · exact (h ((hD a b).mp hb).1).elim
    simp [Dir, h, hfalse]

def flag (b : Bool) : ℤ := if b then 1 else 0

def contribution (T : Finset (Sym2 V)) (f : (↑T : Type) → Bool) (z : Sym2 V) (v : V) : ℤ :=
  if hz : z ∈ T then signed z (f ⟨z,hz⟩) v else 0

theorem contribution_off {T : Finset (Sym2 V)} (f : (↑T : Type) → Bool) {v : V} {e : Sym2 V}
    (h : v ∉ e) : contribution T f e v = 0 := by
  unfold contribution
  split_ifs with he
  · induction e using Sym2.inductionOn with
    | _ a b =>
      have hn : v ≠ a ∧ v ≠ b := by simpa [Sym2.mem_iff] using h
      rcases le_total a b with hab | hba <;> cases f ⟨s(a,b),he⟩ <;>
        simp [signed, flow, unit, min_eq_left, min_eq_right, max_eq_left, max_eq_right, *,
          hn.1, hn.2]
  · rfl

theorem contribution_edge {T : Finset (Sym2 V)} (hT : Loopless T.val)
    (f : (↑T : Type) → Bool) (a b : V) :
    contribution T f s(a,b) a = flag (Dir T f a b) - flag (Dir T f b a) := by
  by_cases h : s(a,b) ∈ T
  · have hn : a ≠ b := fun e => hT a (by simpa [← e] using h)
    rw [dir_swap f hn h]
    rcases lt_or_gt_of_ne hn with hab | hba
    · cases hh : f ⟨s(a,b),h⟩ <;> simp [contribution, signed, Dir, flag, flow, unit,
        h, hab, min_eq_left hab.le, max_eq_right hab.le, hh, hn]
    · cases hh : f ⟨s(a,b),h⟩ <;> simp [contribution, signed, Dir, flag, flow, unit,
        h, hba.asymm, min_eq_right hba.le, max_eq_left hba.le, hh, hn]
  · have hs : s(b,a) ∉ T := (show s(a,b) = s(b,a) from Sym2.eq_swap) ▸ h
    simp [contribution, Dir, flag, h, hs]

theorem choiceSum_eq_sum {T : Finset (Sym2 V)} (hT : Loopless T.val)
    (f : (↑T : Type) → Bool) (v : V) :
    (choiceSum T f) v = ∑ w, (flag (Dir T f v w) - flag (Dir T f w v)) := by
  have hsum : (choiceSum T f) v = ∑ e ∈ T, contribution T f e v := by
    rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
    unfold choiceSum
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun e _ => by simp [contribution, e.2])
  let em : V ↪ Sym2 V := ⟨fun w => s(v,w), fun a b he => by
    rcases Sym2.eq_iff.mp he with ⟨_,hab⟩ | ⟨h₁,h₂⟩
    · exact hab
    · exact h₂.trans h₁⟩
  let J : Finset V := Finset.univ.filter fun w => s(v,w) ∈ T
  have hmap : T.filter (fun e => v ∈ e) = J.map em := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨w, by simp [J, he], rfl⟩
    · rintro ⟨w,hw,rfl⟩
      change s(v,w) ∈ T ∧ v ∈ s(v,w)
      exact ⟨by simpa [J] using hw, by simp⟩
  rw [hsum, ← Finset.sum_subset (Finset.filter_subset (fun e => v ∈ e) T)
    (fun e he hn => contribution_off f (fun hv => hn (Finset.mem_filter.mpr ⟨he,hv⟩))),
    hmap, Finset.sum_map]
  calc
    _ = ∑ w ∈ J, (flag (Dir T f v w) - flag (Dir T f w v)) :=
      Finset.sum_congr rfl fun w _ => contribution_edge hT f v w
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _) 
      intro w _ hw
      have he : s(v,w) ∉ T := by simpa [J] using hw
      rw [← contribution_edge hT f v w, contribution, dif_neg he]

theorem flag_sum (f : V → Bool) :
    ∑ w, flag (f w) = (Nat.card {w // f w = true} : ℤ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [flag]

theorem choiceSum_zero {T : Finset (Sym2 V)} (hT : Loopless T.val)
    (f : (↑T : Type) → Bool) :
    choiceSum T f = 0 ↔
      ∀ v, Nat.card {w // Dir T f v w = true} = Nat.card {w // Dir T f w v = true} := by
  rw [funext_iff]
  apply forall_congr'
  intro v
  rw [Pi.zero_apply, choiceSum_eq_sum hT, Finset.sum_sub_distrib, flag_sum, flag_sum, sub_eq_zero]
  exact Int.ofNat_inj

end Ordered

open OMA.S_arxiv_2611_29726

theorem edgeLoopless (G : SimpleGraph V) [DecidableRel G.Adj] :
    Loopless G.edgeFinset.val := by
  intro v hv
  exact G.irrefl ((G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp hv))

theorem star_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (star G.edgeFinset.val v).card = degree G v := by
  have hn := star_nodup (edgeLoopless G) G.edgeFinset.nodup v
  have he : (star G.edgeFinset.val v).toFinset = G.neighborFinset v := by
    ext w
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_neighborFinset]
  rw [← Multiset.toFinset_card_of_nodup hn, he, SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborSet_eq_degree, degree, Nat.card_eq_fintype_card]

theorem orientation_eq [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    orientationCount G = balanced G.edgeFinset.val := by
  let T := G.edgeFinset
  have hT := edgeLoopless G
  have hRaw {f : V → V → Bool} :
      Raw T f ↔ (∀ u v, f u v = true ↔ G.Adj u v ∧ f v u = false) := by
    simp only [Raw, T, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  let e : Pick T 0 ≃ { D : V → V → Bool // IsEulerianOrientation G D } :=
    { toFun := fun f => ⟨Dir T f.1, hRaw.mp (raw_dir hT f.1),
        (choiceSum_zero hT f.1).mp (by simpa only [zero_add] using f.2)⟩
      invFun := fun D => ⟨fun i => readDir D.1 i, by
        change 0 + choiceSum T (fun i => readDir D.1 i) = 0
        rw [zero_add, choiceSum_zero hT, dir_read hT (hRaw.mpr D.2.1)]
        exact D.2.2⟩
      left_inv := fun f => Subtype.ext (read_Dir hT f.1)
      right_inv := fun D => Subtype.ext (dir_read hT (hRaw.mpr D.2.1)) }
  calc
    orientationCount G = Nat.card (Pick T 0) := Nat.card_congr e.symm
    _ = balanced G.edgeFinset.val := (count_pick T 0).symm

theorem clique_one : orientationCount (⊤ : SimpleGraph (Fin 1)) = 1 := by
  classical
  rw [orientation_eq]
  have h0 : (⊤ : SimpleGraph (Fin 1)).edgeFinset.val = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro z
    induction z using Sym2.inductionOn with
    | _ a b => simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Subsingleton.elim a b]
  rw [h0]
  simp [balanced]

theorem clique_three : orientationCount (⊤ : SimpleGraph (Fin 3)) = 2 := by
  classical
  rw [orientation_eq]
  have he : (⊤ : SimpleGraph (Fin 3)).edgeFinset.val = K3 := by
    apply (Multiset.Nodup.ext (Finset.nodup _) K3_nodup).2
    intro z
    induction z using Sym2.inductionOn with
    | _ a b => simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, K3_mem]
  rw [he]
  exact K3_bal

theorem clique_five : orientationCount (⊤ : SimpleGraph (Fin 5)) = 24 := by
  classical
  rw [orientation_eq]
  have he : (⊤ : SimpleGraph (Fin 5)).edgeFinset.val = K5 := by
    apply (Multiset.Nodup.ext (Finset.nodup _) K5_nodup).2
    intro z
    induction z using Sym2.inductionOn with
    | _ a b => simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, K5_mem]
  rw [he]
  exact K5_bal

theorem for_simple (G : SimpleGraph (Fin n))
    (heven : ∀ v, Even (degree G v)) (hmax : ∀ v, degree G v ≤ 4) :
    (orientationCount G : ℝ) ≤
      ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
        (1 / ((degree G v : ℝ) + 1)) := by
  classical
  have hdeg (v : Fin n) : degree G v = 0 ∨ degree G v = 2 ∨ degree G v = 4 := by
    obtain ⟨k,hk⟩ := heven v
    have := hmax v
    omega
  have hll := edgeLoopless G
  have had : Admissible G.edgeFinset.val := ⟨hll, fun v => by rw [star_degree]; exact hdeg v⟩
  calc
    (orientationCount G : ℝ) = balanced G.edgeFinset.val := by rw [orientation_eq]
    _ ≤ budget G.edgeFinset.val := global_bound _ had
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      rw [W, Multiset.toFinset_card_of_nodup (star_nodup hll G.edgeFinset.nodup v), star_degree]
      rcases hdeg v with hv | hv | hv <;> rw [hv]
      · simp [val, clique_one]
      · change B = (orientationCount (⊤ : SimpleGraph (Fin 3)) : ℝ) ^
          (1 / (((2 : ℕ) : ℝ) + 1))
        rw [clique_three]
        norm_num [B]
      · change A = (orientationCount (⊤ : SimpleGraph (Fin 5)) : ℝ) ^
          (1 / (((4 : ℕ) : ℝ) + 1))
        rw [clique_five]
        norm_num [A]

end OMA.H1Smoothing

-- Step arxiv-2611.29726.R1.H1: hypothesis H1 of reduction arxiv-2611.29726.R1
-- Credit: @apullin

theorem OMA.solution : OMA.R_arxiv_2611_29726_R1.H1 := by
  intro n G _ heven hmax _
  exact OMA.H1Smoothing.for_simple G heven hmax
