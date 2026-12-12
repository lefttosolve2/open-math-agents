import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1
/-! A coarse chromatic bound via counting independent sets. -/
open Erdos1013 SimpleGraph Finset
namespace Lower
variable {V : Type} (G : SimpleGraph V)

def Tri := ∀ a b c, G.Adj a b → G.Adj a c → ¬ G.Adj b c

lemma tri_iff : Tri G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h s hs
    obtain ⟨a,b,c,x,y,z,_⟩ := is3Clique_iff.mp hs
    exact h a b c x y z
  · intro h a b c x y z
    exact h _ (is3Clique_iff.mpr ⟨a,b,c,x,y,z,rfl⟩)

-- Mycielski extension. The true layer consists of clones, all adjacent to the new apex.
def edge : Option (V × Bool) → Option (V × Bool) → Prop
  | none, none => False
  | none, some x | some x, none => x.2 = true
  | some x, some y => G.Adj x.1 y.1 ∧ (x.2 = false ∨ y.2 = false)

def liftG : SimpleGraph (Option (V × Bool)) where
  Adj := edge G
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp only [edge] <;> grind [SimpleGraph.Adj.symm]
  loopless := by
    constructor
    intro x
    cases x <;> simp [edge]

lemma liftTri (h : Tri G) : Tri (liftG G) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp only [liftG, edge] <;> grind [Tri]

lemma liftColor {k : ℕ} (h : G.Colorable k) : (liftG G).Colorable (k+1) := by
  obtain ⟨C⟩ := h
  refine ⟨Coloring.mk (fun x => match x with
    | none => Fin.last k
    | some a => (C a.1).castSucc) ?_⟩
  intro x y e
  cases x <;> cases y <;> simp only [liftG, edge] at e
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  · exact fun he => C.valid e.1 (Fin.castSucc_injective k he)

lemma dropColor {k : ℕ} (h : (liftG G).Colorable (k+1)) : G.Colorable k := by
  obtain ⟨C⟩ := h
  let f (v : V) := if C (some (v,false)) = C none then C (some (v,true)) else C (some (v,false))
  have hf (v : V) : f v ≠ C none := by
    unfold f
    split
    · exact C.valid (show (liftG G).Adj (some (v,true)) none from rfl)
    · assumption
  let g (v : V) : {i // i ≠ C none} := ⟨f v,hf v⟩
  have hc : Fintype.card {i // i ≠ C none} = k := by simp
  rw [← hc]
  apply Coloring.colorable (Coloring.mk g (G := G) ?_)
  intro v w e he
  have eq : f v = f w := congrArg Subtype.val he
  unfold f at eq
  split at eq <;> split at eq
  · exact C.valid (show (liftG G).Adj (some (v,false)) (some (w,false)) from
      ⟨e, Or.inl rfl⟩) (by grind)
  · exact C.valid (show (liftG G).Adj (some (v,true)) (some (w,false)) from
      ⟨e, Or.inr rfl⟩) eq
  · exact C.valid (show (liftG G).Adj (some (v,false)) (some (w,true)) from
      ⟨e, Or.inl rfl⟩) eq
  · exact C.valid (show (liftG G).Adj (some (v,false)) (some (w,false)) from
      ⟨e, Or.inl rfl⟩) eq

lemma existG (k : ℕ) : ∃ n : ℕ, ∃ H : SimpleGraph (Fin n), Tri H ∧
    H.Colorable (k+1) ∧ ¬ H.Colorable k := by
  induction k with
  | zero =>
    refine ⟨1, ⊥, by simp [Tri], colorable_one_iff.mpr rfl, ?_⟩
    rintro ⟨C⟩
    exact Fin.elim0 (C 0)
  | succ k ih =>
    obtain ⟨n,H,t,c,d⟩ := ih
    let e := (Fintype.equivFin (Option (Fin n × Bool))).symm
    let i := Iso.comap e (liftG H)
    refine ⟨_, (liftG H).comap e, ?_, Colorable.of_hom i.toHom (liftColor H c), ?_⟩
    · exact fun a b c => liftTri H t (e a) (e b) (e c)
    · exact fun h => d (dropColor H (Colorable.of_hom i.symm.toHom h))

open scoped Classical
def Indep (I : Finset V) := ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b

-- Fix the part R outside N. The possible portions inside N form a powerset,
-- since N is independent. If its ground set has more than r vertices,
-- pairing complementary portions gives the required average size.
lemma fiber (t : Tri G) (S : Finset V) (v : V) (N R : Finset V)
    (hn : ∀ x, x ∈ N ↔ x ∈ S ∧ G.Adj v x)
    (F : Finset (Finset V))
    (hf : ∀ I, I ∈ F ↔ I ⊆ S ∧ Indep G I ∧ v ∉ I ∧ I \ N = R)
    (r : ℕ) :
    r * #F ≤ r * 2^r + 2 * ∑ I ∈ F, #(I ∩ N) := by
  let M := F.biUnion (fun I => I ∩ N)
  have hm (x : V) : x ∈ M ↔ ∃ I ∈ F, x ∈ I ∧ x ∈ N := by simp [M]
  have sub (I) (hi : I ∈ F) : I ∩ N ⊆ M := by
    intro x hx
    exact (hm x).2 ⟨I, hi, mem_inter.mp hx⟩
  have dec (I) (hi : I ∈ F) : I = R ∪ (I ∩ N) := by
    rw [← ((hf I).mp hi).2.2.2]
    ext
    simp
    tauto
  by_cases h : #M ≤ r
  · have hc : #F ≤ #(M.powerset) := by
      apply card_le_card_of_injOn (fun I => I ∩ N)
      · exact fun I hi => mem_powerset.mpr (sub I hi)
      · intro I hi J hj he
        exact (dec I hi).trans ((congrArg (R ∪ ·) he).trans (dec J hj).symm)
    rw [card_powerset] at hc
    exact le_add_right (Nat.mul_le_mul_left r (hc.trans (Nat.pow_le_pow_right (by decide) h)))
  let f := fun I : Finset V => R ∪ (M \ I)
  have fm (I) (hi : I ∈ F) : f I ∈ F := by
    rw [hf]
    have hI := (hf I).mp hi
    have hr (x) : x ∈ R ↔ x ∈ I ∧ x ∉ N := by rw [← hI.2.2.2, mem_sdiff]
    have hM (x) (hx : x ∈ M) : x ∈ S ∧ G.Adj v x ∧ x ≠ v ∧
        ∀ y ∈ R, ¬ G.Adj x y ∧ ¬ G.Adj y x := by
      obtain ⟨J,hj,hx,hN⟩ := (hm x).mp hx
      obtain ⟨_,hj,_,eq⟩ := (hf J).mp hj
      have ha := (hn x).mp hN
      refine ⟨ha.1,ha.2,ha.2.ne.symm,?_⟩
      intro y hy
      rw [← eq] at hy
      exact ⟨hj x hx y (mem_sdiff.mp hy).1, hj y (mem_sdiff.mp hy).1 x hx⟩
    unfold f
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact hI.1 (hr x |>.mp hx).1
      · exact (hM x (mem_sdiff.mp hx).1).1
    · intro x hx y hy
      simp only [mem_union, mem_sdiff] at hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact hI.2.1 x ((hr x).mp hx).1 y ((hr y).mp hy).1
      · exact ((hM y hy.1).2.2.2 x hx).2
      · exact ((hM x hx.1).2.2.2 y hy).1
      · exact t v x y (hM x hx.1).2.1 (hM y hy.1).2.1
    · simp only [mem_union, mem_sdiff, hr]
      grind
    · ext x
      simp only [mem_union, mem_sdiff, hr]
      grind
  have flip (I) (hi : I ∈ F) : f I ∩ N = M \ (I ∩ N) := by
    have eq := ((hf I).mp hi).2.2.2
    unfold f
    rw [← eq]
    ext x
    have : x ∈ M → x ∈ N := by rw [hm]; grind
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have inv (I) (hi : I ∈ F) : f (f I) = I := by
    rw [dec _ (fm _ (fm I hi)), flip _ (fm I hi), flip I hi,
      Finset.sdiff_sdiff_eq_self (sub I hi), ← dec I hi]
  have eq : ∑ I ∈ F, #(f I ∩ N) = ∑ I ∈ F, #(I ∩ N) :=
    sum_nbij' f f fm fm inv inv (fun _ _ => rfl)
  have hl : ∑ _I ∈ F, r ≤ ∑ I ∈ F, (#(f I ∩ N) + #(I ∩ N)) := by
    apply sum_le_sum
    intro I hi
    rw [flip I hi, card_sdiff_add_card_eq_card (sub I hi)]
    omega
  rw [sum_add_distrib, eq, sum_const, smul_eq_mul] at hl
  rw [mul_comm r (#F), two_mul]
  omega

-- For sets omitting v, group by the part outside its neighborhood. Each
-- group can be charged to a different independent set containing v.
lemma localCount (t : Tri G) (S : Finset V) (v : V) (hv : v ∈ S)
    (N : Finset V) (hn : ∀ x, x ∈ N ↔ x ∈ S ∧ G.Adj v x)
    (A : Finset (Finset V)) (ha : ∀ I, I ∈ A ↔ I ⊆ S ∧ Indep G I) (r : ℕ) :
    r * #A ≤ r * (2^r + 1) * (∑ I ∈ A, if v ∈ I then 1 else 0) +
      2 * ∑ I ∈ A, #(I ∩ N) := by
  let B := A.filter (fun I => v ∉ I)
  let C := A.filter (fun I => v ∈ I)
  let g := fun I : Finset V => I \ N
  let D := B.image g
  have maps : ∀ I ∈ B, g I ∈ D := fun I hi => mem_image_of_mem g hi
  have small : #D ≤ #C := by
    apply card_le_card_of_injOn (fun R => insert v R)
    · intro R hr
      obtain ⟨I,hi,rfl⟩ := mem_image.mp hr
      obtain ⟨hs,hd⟩ := (ha I).mp (mem_filter.mp hi).1
      refine mem_filter.mpr ⟨(ha _).mpr ?_, mem_insert_self _ _⟩
      refine ⟨insert_subset hv (Subset.trans sdiff_subset hs),?_⟩
      intro x hx y hy
      simp only [g,mem_insert,mem_sdiff] at hx hy
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · exact by simp
      · exact fun e => hy.2 ((hn y).mpr ⟨hs hy.1,e⟩)
      · exact fun e => hx.2 ((hn x).mpr ⟨hs hx.1,e.symm⟩)
      · exact hd x hx.1 y hy.1
    · have aux (R) (hr : R ∈ D) : v ∉ R := by
        obtain ⟨I,hi,rfl⟩ := mem_image.mp hr
        exact fun h => (mem_filter.mp hi).2 (mem_sdiff.mp h).1
      intro R hr T ht he
      simpa [aux R hr, aux T ht] using congrArg (fun U : Finset V => U.erase v) he
  have total := sum_le_sum (s := D) (fun R _ =>
    fiber G t S v N R hn (B.filter (fun I => g I = R))
      (by intro I; simp [B,ha,g,and_assoc]) r)
  simp only [sum_add_distrib, ← mul_sum] at total
  have hc := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hc
  rw [hc, sum_fiberwise_of_maps_to maps, sum_const, smul_eq_mul] at total
  have hb : ∑ I ∈ B, #(I ∩ N) ≤ ∑ I ∈ A, #(I ∩ N) :=
    sum_le_sum_of_subset (filter_subset _ _)
  have eq : #C + #B = #A := card_filter_add_card_filter_not _
  have ce : (∑ I ∈ A, if v ∈ I then 1 else 0) = #C := by
    rw [← sum_filter]; simp [C]
  rw [ce, ← eq]
  nlinarith [Nat.mul_le_mul_right (r * 2^r) small]

-- Sum over vertices. Each selected vertex contributes at most the independence
-- number to the sum of neighborhood counts, by triangle-freeness.
lemma globalCount (t : Tri G) (S : Finset V) (r : ℕ) :
    ∃ I ⊆ S, Indep G I ∧ r * #S ≤ r * (2^r + 1) * #I + 2 * (#I * #I) := by
  let A := S.powerset.filter (Indep G)
  have ha (I) : I ∈ A ↔ I ⊆ S ∧ Indep G I := by simp [A]
  have ap : A.Nonempty := ⟨∅, (ha _).mpr (by simp [Indep])⟩
  obtain ⟨J,hj,maxJ⟩ := exists_max_image A Finset.card ap
  refine ⟨J, ((ha _).mp hj).1, ((ha _).mp hj).2, ?_⟩
  let N := fun v => S.filter (G.Adj v)
  have hn (v x) : x ∈ N v ↔ x ∈ S ∧ G.Adj v x := mem_filter
  have bound (x) : #(N x) ≤ #J := by
    apply maxJ
    rw [ha]
    exact ⟨filter_subset _ _, fun a p b q => t x a b ((hn x a).mp p).2 ((hn x b).mp q).2⟩
  have deg (I) (hi : I ∈ A) : ∑ v ∈ S, #(I ∩ N v) ≤ #J * #J := by
    have eq (v) : #(I ∩ N v) = ∑ x ∈ I, if G.Adj x v then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [mem_inter,hn,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2.symm⟩, fun h => ⟨h.1, ((ha _).mp hi).1 h.1,h.2.symm⟩⟩
    simp_rw [eq]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ I, #J := by
        apply sum_le_sum
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact bound x
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (#J) (maxJ I hi)
  have p := sum_le_sum (s := S) (fun v hv => localCount G t S v hv (N v) (hn v) A ha r)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_comm (s := S) (t := A), sum_comm (s := S) (t := A)] at p
  have q : ∑ I ∈ A, ∑ v ∈ S, (if v ∈ I then 1 else 0) ≤ #A * #J := by
    calc
      _ ≤ ∑ _I ∈ A, #J := by
        apply sum_le_sum
        intro I hi
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact (card_le_card (show S.filter (· ∈ I) ⊆ I from fun _ h => (mem_filter.mp h).2)).trans (maxJ I hi)
      _ = _ := by simp
  have u := sum_le_sum (s := A) deg
  rw [sum_const,smul_eq_mul] at u
  have w := p.trans (Nat.add_le_add (Nat.mul_le_mul_left _ q) (Nat.mul_le_mul_left _ u))
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ap)
  nlinarith only [w]

def Paint (S : Finset V) (k : ℕ) := ∃ c : V → ℕ, (∀ v ∈ S, c v < k) ∧
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

lemma size (S : Finset V) (k : ℕ) (h : ¬ Paint G S k) : k < #S := by
  by_contra! he
  let e := Fintype.equivFin (↥S)
  apply h
  refine ⟨fun x => if hx : x ∈ S then (e ⟨x,hx⟩).val else 0, ?_, ?_⟩
  · intro v hv
    dsimp only
    rw [dif_pos hv]
    exact lt_of_lt_of_le (e ⟨v,hv⟩).isLt (by simpa using he)
  · intro x hx y hy a
    dsimp only
    rw [dif_pos hx,dif_pos hy]
    exact fun eq => a.ne (congrArg Subtype.val (e.injective (Fin.ext eq)))

lemma remove (S I : Finset V) (hi : Indep G I) (k : ℕ) (h : ¬ Paint G S (k+1)) :
    ¬ Paint G (S \ I) k := by
  rintro ⟨c,hc,hd⟩
  apply h
  refine ⟨fun v => if v ∈ I then k else c v, ?_, ?_⟩
  · intro v hv
    dsimp only
    split
    · omega
    · exact Nat.lt_succ_of_lt (hc v (mem_sdiff.mpr ⟨hv,by assumption⟩))
  · intro x hx y hy a
    dsimp only
    split <;> split
    · exact (hi x (by assumption) y (by assumption) a).elim
    · exact (hc y (mem_sdiff.mpr ⟨hy,by assumption⟩)).ne'
    · exact (hc x (mem_sdiff.mpr ⟨hx,by assumption⟩)).ne
    · exact hd x (mem_sdiff.mpr ⟨hx,by assumption⟩) y (mem_sdiff.mpr ⟨hy,by assumption⟩) a

lemma grow (r m n a : ℕ) (hr : 0 < r) (hm : 16 * 2^r ≤ m)
    (hp : r*m^2 ≤ 100*n) (hq : r*n ≤ r*(2^r+1)*a + 2*(a*a)) :
    r*(m+1)^2 ≤ 100*(n+a) := by
  have h1 : 8*(2^r+1) ≤ m := by
    have : 0 < (2:ℕ)^r := by positivity
    omega
  have h2 : r*m ≤ 30*a := by
    by_contra! h
    have x := Nat.mul_le_mul_left r hp
    have y := Nat.mul_le_mul_right (r*a) h1
    have z := Nat.mul_le_mul_right a h.le
    have w := Nat.mul_lt_mul_of_pos_left h (show 0 < r*m by omega)
    nlinarith only [x,y,z,w,hq]
  have : r ≤ r*m := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

-- Removing a maximum independent set costs at most one color. The count
-- above supplies enough vertices for the increment of the quadratic bound.
lemma lower (t : Tri G) (r b : ℕ) (hr : 0 < r) (hb : 256 * 8^r ≤ b)
    (m : ℕ) (hm : 16 * 2^r ≤ m) (S : Finset V) (h : ¬ Paint G S (b+m)) :
    r*m^2 ≤ 100 * #S := by
  induction m, hm using Nat.le_induction generalizing S with
  | base =>
    have hs := size G S _ h
    have aux : r ≤ 2^r := (Nat.lt_two_pow_self).le
    calc
      _ ≤ 2^r * (16 * 2^r)^2 := Nat.mul_le_mul_right _ aux
      _ = 256 * 8^r := by rw [show 8 = (2:ℕ)^3 by decide, ← pow_mul, Nat.mul_comm 3 r, pow_mul]; ring
      _ ≤ _ := by omega
  | succ m hm ih =>
    obtain ⟨I,hs,hi,hq⟩ := globalCount G t S r
    have hp := ih (S \ I) (remove G S I hi (b+m) h)
    have eq := card_sdiff_add_card_eq_card hs
    have H := grow r m (#(S \ I)) (#I) hr hm hp
      ((Nat.mul_le_mul_left _ (card_le_card sdiff_subset)).trans hq)
    rwa [eq] at H

lemma witness (k : ℕ) :
    ∃ H : SimpleGraph (Fin (h3 (k+1))), Tri H ∧ ¬ Paint H univ k := by
  obtain ⟨n,G,t,c,d⟩ := existG k
  have hn : {m : ℕ | ∃ H : SimpleGraph (Fin m), H.CliqueFree 3 ∧
      H.chromaticNumber = ↑(k+1)}.Nonempty := by
    refine ⟨n,G,(tri_iff G).mp t,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨c,d⟩
  obtain ⟨H,hf,he⟩ := Nat.sInf_mem hn
  conv at he => rhs; rw [Nat.cast_add,Nat.cast_one]
  refine ⟨H,(tri_iff H).mpr hf,?_⟩
  rintro ⟨f,hf',hg⟩
  apply (chromaticNumber_eq_iff_colorable_not_colorable.mp he).2
  exact ⟨Coloring.mk (fun v => (⟨f v,hf' v (mem_univ _)⟩ : Fin k))
    (fun {v w} e h => hg v (mem_univ _) w (mem_univ _) e (congrArg Fin.val h))⟩

lemma estimate (k : ℕ) (hk : 8^8 ≤ k) :
    (k : ℝ)^2 * Real.log k ≤ 25200 * (h3 k : ℝ) := by
  let r := Nat.log 8 k / 2
  have hl : 8 ≤ Nat.log 8 k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hk
  have hr : 4 ≤ r := by unfold r; omega
  have hb : 8^r * 4096 ≤ k := by
    rw [show 4096 = (8:ℕ)^4 by decide, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show r+4 ≤ Nat.log 8 k by unfold r; omega)).trans
      (Nat.pow_log_le_self _ (by omega))
  have hu : k ≤ 8^(4*r) := (Nat.lt_pow_succ_log_self (by decide : 1 < 8) k).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold r; omega))
  have logb : Real.log k ≤ 28 * (r : ℝ) := by
    have hu' : (k : ℝ) ≤ 8^(4*r) := by exact_mod_cast hu
    have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hh := Real.log_le_log hp hu'
    rw [Real.log_pow] at hh
    push_cast at hh
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8))
      (Nat.cast_nonneg (α := ℝ) r)]
  let b := k / 2
  let m := k - 1 - b
  have hb' : 256 * 8^r ≤ b := by unfold b; omega
  have hm : 16 * 2^r ≤ m := by
    have : (2:ℕ)^r ≤ 8^r := Nat.pow_le_pow_left (by decide) _
    unfold m b
    omega
  have hkm : k ≤ 3*m := by unfold m b; omega
  have eq : k = b+m+1 := by unfold m b; omega
  have hnat : r*m^2 ≤ 100 * h3 k := by
    obtain ⟨H,t,h⟩ := witness (b+m)
    have p := lower H t r b (by omega) hb' m hm univ h
    rw [card_univ, Fintype.card_fin, ← eq] at p
    exact p
  have hsq : (k : ℝ)^2 ≤ (3*(m : ℝ))^2 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkm) _
  have hreal : (r : ℝ)*m^2 ≤ 100 * (h3 k : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ (3*(m : ℝ))^2 * (28 * r) :=
      mul_le_mul hsq logb (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) (by positivity)
    _ ≤ _ := by linarith

end Lower

open Filter
theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1.H1 := by
  refine ⟨1/25200, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (8^8 : ℕ)] with k hk
  apply (le_div_iff₀ (OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1.scale_pos k (by omega))).2
  linarith [Lower.estimate k hk]
