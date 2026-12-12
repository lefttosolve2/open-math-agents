import OMAStatements.S_mo_382335

namespace OMA.P_mo_382335

open OMA.S_mo_382335

/-! ### Section 0: Elementary List, Int, Perm, and Bijection Lemmas -/

private theorem int_sum_append (l1 l2 : List Int) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [ih, Int.add_assoc]

private theorem int_prod_append (l1 l2 : List Int) : (l1 ++ l2).prod = l1.prod * l2.prod := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [ih, Int.mul_assoc]

private theorem int_sum_map_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Int.mul_add]

private theorem int_sum_map_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Int.add_mul]

private theorem int_sum_map_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map fun a => - f a).sum = - (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Int.neg_add]

private theorem int_sum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, ih]

private theorem int_sum_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem int_sum_map_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
      (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil =>
    induction l2 with
    | nil => rfl
    | cons b t2 ih2 => simp only [List.map_nil, List.sum_nil] at ih2 ⊢; simp only [List.map_cons, List.sum_cons, Int.zero_add]; exact ih2
  | cons a t1 ih1 =>
    simp only [List.map_cons, List.sum_cons, ih1, ← int_sum_map_add]

private theorem int_prod_map_mul {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc (g a), Int.mul_comm (g a), Int.mul_assoc]

private theorem int_prod_map_const {α : Type} (l : List α) (c : Int) :
    (l.map fun _ => c).prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons _ t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Int.pow_succ, Int.mul_comm]

private theorem int_prod_sign_filter {α : Type} (l : List α) (p : α → Bool) :
    (l.map fun a => if p a then (-1 : Int) else 1).prod = (-1 : Int) ^ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    cases p a with
    | false => simp [ih]
    | true => simp [ih, Int.pow_succ, Int.mul_comm]

private theorem int_sum_perm {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem int_prod_perm {l1 l2 : List Int} (h : l1.Perm l2) : l1.prod = l2.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [List.prod_cons, ← Int.mul_assoc]
    rw [Int.mul_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem int_sum_map_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Int) :
    (l1.map f).sum = (l2.map f).sum :=
  int_sum_perm (h.map f)

private theorem int_prod_map_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Int) :
    (l1.map f).prod = (l2.map f).prod :=
  int_prod_perm (h.map f)

private theorem list_map_congr {α β : Type} {l : List α} {f g : α → β}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hat, hndt⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hndt (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    rintro ⟨b, hb, hba⟩
    have heq : b = a := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hba
    exact hat (heq ▸ hb)

private theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hat, hndt⟩
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
            ih hndt (fun b hb => hf b (List.mem_cons_of_mem _ hb))
              (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc),
            ?_⟩
    intro y1 hya y2 hyt heq
    subst heq
    rcases List.mem_flatMap.mp hyt with ⟨b, hb, hyb⟩
    have hne : a ≠ b := fun h => hat (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hne y1 hya hyb

private theorem mem_left_of_mem_zip {α β : Type} {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : (a, b) ∈ l1.zip l2) : a ∈ l1 := by
  induction l1 generalizing l2 with
  | nil => simp at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih htail)

private theorem nodup_bij_perm {α β : Type} (l1 : List α) (l2 : List β)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup) (F : α → β) (G : β → α)
    (hF : ∀ a ∈ l1, F a ∈ l2 ∧ G (F a) = a)
    (hG : ∀ b ∈ l2, G b ∈ l1 ∧ F (G b) = b) :
    (l1.map F).Perm l2 := by
  have hndF : (l1.map F).Nodup := by
    apply nodup_map_of_inj_on hnd1
    intro a1 ha1 a2 ha2 heq
    have h1 := (hF a1 ha1).2
    have h2 := (hF a2 ha2).2
    rw [heq] at h1
    exact h1.symm.trans h2
  refine (List.perm_ext_iff_of_nodup hndF hnd2).mpr ?_
  intro b
  constructor
  · intro hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact (hF a ha).1
  · intro hb
    exact List.mem_map.mpr ⟨G b, (hG b hb).1, (hG b hb).2⟩

/-! ### Section 1: Lemmas on `insertEverywhere`, `perms`, `neighbors`, and `allLocalPerms` -/

private theorem mem_insertEverywhere {α : Type} (x : α) (l q : List α) :
    q ∈ insertEverywhere x l ↔ ∃ l1 l2, l = l1 ++ l2 ∧ q = l1 ++ x :: l2 := by
  induction l generalizing q with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton]
    constructor
    · intro h; exact ⟨[], [], rfl, h⟩
    · rintro ⟨l1, l2, h1, h2⟩
      cases l1 with
      | nil => cases l2 with | nil => exact h2 | cons _ _ => simp at h1
      | cons _ _ => simp at h1
  | cons y ys ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨q', hq', rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · rcases (ih q').mp hq' with ⟨l1, l2, rfl, rfl⟩
        exact ⟨y :: l1, l2, rfl, rfl⟩
    · rintro ⟨l1, l2, h1, h2⟩
      cases l1 with
      | nil =>
        simp only [List.nil_append] at h1 h2
        left; rw [h2, h1]
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        right
        exact ⟨zs ++ x :: l2, (ih _).mpr ⟨zs, l2, rfl, rfl⟩, h2.symm⟩

private theorem insertEverywhere_map {α β : Type} (f : α → β) (x : α) (l : List α) :
    insertEverywhere (f x) (l.map f) = (insertEverywhere x l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, insertEverywhere, ih, List.map_map]
    congr 1

private theorem perms_map {α β : Type} (f : α → β) (l : List α) :
    perms (l.map f) = (perms l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, perms, ih, List.flatMap_map, List.map_flatMap]
    congr 1
    funext p
    exact insertEverywhere_map f x p

private theorem mem_perms_iff {α : Type} (l p : List α) :
    p ∈ perms l ↔ p.Perm l := by
  induction l generalizing p with
  | nil =>
    simp only [perms, List.mem_singleton, List.perm_nil]
  | cons x xs ih =>
    simp only [perms, List.mem_flatMap, mem_insertEverywhere]
    constructor
    · rintro ⟨q, hq, l1, l2, rfl, rfl⟩
      have hperm : (l1 ++ l2).Perm xs := (ih _).mp hq
      exact List.perm_middle.trans (List.Perm.cons x hperm)
    · intro hp
      have hx : x ∈ p := hp.mem_iff.mpr (List.mem_cons_self ..)
      rcases List.append_of_mem hx with ⟨l1, l2, rfl⟩
      have hq : (l1 ++ l2).Perm xs := by
        have h1 : (x :: (l1 ++ l2)).Perm (x :: xs) := List.perm_middle.symm.trans hp
        exact (List.perm_cons x).mp h1
      exact ⟨l1 ++ l2, (ih _).mpr hq, l1, l2, rfl, rfl⟩

private theorem insertEverywhere_nodup {α : Type} (x : α) (l : List α) (hx : x ∉ l) :
    (insertEverywhere x l).Nodup := by
  induction l with
  | nil => simp [insertEverywhere]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    rcases hx with ⟨hxy, hxys⟩
    simp only [insertEverywhere, List.nodup_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, _, hq⟩
      simp only [List.cons.injEq] at hq
      exact hxy hq.1.symm
    · apply nodup_map_of_inj_on (ih hxys)
      intro a _ b _ hab
      exact (List.cons.inj hab).2

private theorem perms_nodup {α : Type} (l : List α) (hnd : l.Nodup) : (perms l).Nodup := by
  induction l with
  | nil => simp [perms]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxs, hnd_xs⟩
    simp only [perms]
    refine nodup_flatMap_of (ih hnd_xs) ?_ ?_
    · intro q hq
      have hperm : q.Perm xs := (mem_perms_iff xs q).mp hq
      have hxq : x ∉ q := fun h => hxs (hperm.mem_iff.mp h)
      exact insertEverywhere_nodup x q hxq
    · intro q1 hq1 q2 hq2 hne r hr1 hr2
      rcases (mem_insertEverywhere x q1 r).mp hr1 with ⟨l1, l2, rfl, hr_eq⟩
      rcases (mem_insertEverywhere x q2 r).mp hr2 with ⟨m1, m2, rfl, hr_eq2⟩
      have hxq1 : x ∉ l1 ++ l2 := fun h => hxs (((mem_perms_iff xs _).mp hq1).mem_iff.mp h)
      have hxq2 : x ∉ m1 ++ m2 := fun h => hxs (((mem_perms_iff xs _).mp hq2).mem_iff.mp h)
      have hsplit : l1 = m1 ∧ l2 = m2 := by
        have heq : l1 ++ x :: l2 = m1 ++ x :: m2 := hr_eq.symm.trans hr_eq2
        clear hr1 hr2 hr_eq hr_eq2 hq1 hq2 hne
        induction l1 generalizing m1 with
        | nil =>
          cases m1 with
          | nil => simp at heq; exact ⟨rfl, heq⟩
          | cons b bs =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exfalso; apply hxq2; rw [heq.1]; exact List.mem_append_left _ (List.mem_cons_self ..)
        | cons a as ihl =>
          cases m1 with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exfalso; apply hxq1; rw [← heq.1]; exact List.mem_append_left _ (List.mem_cons_self ..)
          | cons b bs =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, htail⟩
            have hxq1' : x ∉ as ++ l2 := fun h => hxq1 (List.mem_cons_of_mem _ h)
            have hxq2' : x ∉ bs ++ m2 := fun h => hxq2 (List.mem_cons_of_mem _ h)
            rcases ihl bs hxq1' hxq2' htail with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl⟩
      rcases hsplit with ⟨rfl, rfl⟩
      exact hne rfl

private theorem neighbors_cons (e : Nat × Nat) (rest : List (Nat × Nat)) (v : Nat) :
    neighbors (e :: rest) v =
      if e.1 == v then e.2 :: neighbors rest v
      else if e.2 == v then e.1 :: neighbors rest v
      else neighbors rest v := by
  simp only [neighbors, List.filterMap_cons]
  cases e.1 == v <;> cases e.2 == v <;> rfl

private theorem mem_neighbors_iff (edges : List (Nat × Nat)) (v u : Nat)
    (hnl : ∀ e ∈ edges, e.1 ≠ e.2) :
    u ∈ neighbors edges v ↔ (v, u) ∈ edges ∨ (u, v) ∈ edges := by
  induction edges with
  | nil => simp [neighbors]
  | cons e rest ih =>
    have hne : e.1 ≠ e.2 := hnl e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => hnl e' (List.mem_cons_of_mem _ he'))
    rw [neighbors_cons]
    by_cases h1 : e.1 = v
    · have hb1 : (e.1 == v) = true := beq_iff_eq.mpr h1
      simp only [hb1, ↓reduceIte, List.mem_cons, ih']
      constructor
      · rintro (rfl | h)
        · left; left; cases e; simp only at h1; subst h1; rfl
        · rcases h with h | h
          · left; right; exact h
          · right; right; exact h
      · rintro ((h | h) | (h | h))
        · left; rw [← h]
        · right; left; exact h
        · exfalso; cases e; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact hne h1
        · right; right; exact h
    · have hb1 : (e.1 == v) = false := beq_false_of_ne h1
      by_cases h2 : e.2 = v
      · have hb2 : (e.2 == v) = true := beq_iff_eq.mpr h2
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih']
        constructor
        · rintro (rfl | h)
          · right; left; cases e; simp only at h2; subst h2; rfl
          · rcases h with h | h
            · left; right; exact h
            · right; right; exact h
        · rintro ((h | h) | (h | h))
          · exfalso; rw [← h] at h1; exact h1 rfl
          · right; left; exact h
          · left; rw [← h]
          · right; right; exact h
      · have hb2 : (e.2 == v) = false := beq_false_of_ne h2
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, ih', List.mem_cons]
        constructor
        · rintro (h | h)
          · left; right; exact h
          · right; right; exact h
        · rintro ((h | h) | (h | h))
          · exfalso; rw [← h] at h1; exact h1 rfl
          · left; exact h
          · exfalso; rw [← h] at h2; exact h2 rfl
          · right; exact h

private theorem neighbors_nodup (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (v : Nat) : (neighbors edges v).Nodup := by
  rcases hv with ⟨hnd, hrng, hno_opp⟩
  induction edges with
  | nil => simp [neighbors]
  | cons e rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨he_not_in, hnd_rest⟩
    have hrng_e := hrng e (List.mem_cons_self ..)
    have hrng_rest : ∀ e' ∈ rest, e'.1 < n ∧ e'.2 < n ∧ e'.1 ≠ e'.2 :=
      fun e' he' => hrng e' (List.mem_cons_of_mem _ he')
    have hno_opp_rest : ∀ e' ∈ rest, (e'.2, e'.1) ∉ rest :=
      fun e' he' hmem => hno_opp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hmem)
    have ih' := ih hnd_rest hrng_rest hno_opp_rest
    have hnl_rest : ∀ e' ∈ rest, e'.1 ≠ e'.2 := fun e' he' => (hrng_rest e' he').2.2
    rw [neighbors_cons]
    by_cases h1 : e.1 = v
    · have hb1 : (e.1 == v) = true := beq_iff_eq.mpr h1
      simp only [hb1, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih'⟩
      rw [mem_neighbors_iff rest v e.2 hnl_rest]
      rintro (hm | hm)
      · apply he_not_in; cases e; simp only at h1; subst h1; exact hm
      · apply hno_opp e (List.mem_cons_self ..)
        apply List.mem_cons_of_mem
        cases e; simp only at h1; subst h1; exact hm
    · have hb1 : (e.1 == v) = false := beq_false_of_ne h1
      by_cases h2 : e.2 = v
      · have hb2 : (e.2 == v) = true := beq_iff_eq.mpr h2
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih'⟩
        rw [mem_neighbors_iff rest v e.1 hnl_rest]
        rintro (hm | hm)
        · apply hno_opp e (List.mem_cons_self ..)
          apply List.mem_cons_of_mem
          cases e; simp only at h2; subst h2; exact hm
        · apply he_not_in; cases e; simp only at h2; subst h2; exact hm
      · have hb2 : (e.2 == v) = false := beq_false_of_ne h2
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem lookupAssoc_zip_of_nodup (ks vs : List Nat) (hnd : ks.Nodup)
    (hlen : ks.length = vs.length) :
    ∀ k v, (k, v) ∈ ks.zip vs → lookupAssoc (ks.zip vs) k = v := by
  induction ks generalizing vs with
  | nil => intro k v h; simp at h
  | cons a as ih =>
    cases vs with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha, hnd_as⟩
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro k v hmem
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      simp only [List.zip_cons_cons, lookupAssoc]
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · simp
      · have hne : a ≠ k := by
          intro heq
          subst heq
          exact ha (mem_left_of_mem_zip htail)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact ih bs hnd_as hlen k v htail

private theorem map_lookupAssoc_zip (ks vs : List Nat) (hnd : ks.Nodup)
    (hlen : ks.length = vs.length) :
    ks.map (lookupAssoc (ks.zip vs)) = vs := by
  induction ks generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    cases vs with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha, hnd_as⟩
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.zip_cons_cons, lookupAssoc, beq_self_eq_true, ↓reduceIte]
      congr 1
      have hcongr : as.map (fun k => if (a == k) = true then b else lookupAssoc (as.zip bs) k) =
          as.map (lookupAssoc (as.zip bs)) := by
        apply list_map_congr
        intro k hk
        have hne : a ≠ k := fun heq => ha (heq ▸ hk)
        simp [beq_false_of_ne hne]
      rw [hcongr]
      exact ih bs hnd_as hlen

private theorem foldr_cart_mem_clean {α : Type} (ls : List (List α)) (ps : List α) :
    ps ∈ ls.foldr (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]] ↔
      ps.length = ls.length ∧ ∀ i, (hi : i < ls.length) →
        ∃ x, ps[i]? = some x ∧ x ∈ ls[i]'hi := by
  induction ls generalizing ps with
  | nil =>
    simp only [List.foldr_nil, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons l rest ih =>
    simp only [List.foldr_cons, List.mem_flatMap, List.mem_map, List.length_cons]
    constructor
    · rintro ⟨p, hp, qs, hqs, rfl⟩
      rcases (ih qs).mp hqs with ⟨hlen, hall⟩
      refine ⟨by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨p, rfl, hp⟩
      | succ k => exact hall k (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hlen, hall⟩
      cases ps with
      | nil => simp at hlen
      | cons p qs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rcases hall 0 (Nat.zero_lt_succ _) with ⟨x, hx, hxl⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        have hqs : qs ∈ rest.foldr (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]] := by
          apply (ih qs).mpr
          refine ⟨hlen, fun k hk => hall (k + 1) (Nat.succ_lt_succ hk)⟩
        exact ⟨p, hxl, qs, hqs, rfl⟩

private theorem foldr_cart_nodup {α : Type} (ls : List (List α)) (hnd : ∀ l ∈ ls, l.Nodup) :
    (ls.foldr (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]]).Nodup := by
  induction ls with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldr_cons]
    have hndl : l.Nodup := hnd l (List.mem_cons_self ..)
    have hnd_acc := ih (fun l' hl' => hnd l' (List.mem_cons_of_mem _ hl'))
    refine nodup_flatMap_of hndl ?_ ?_
    · intro p _
      apply nodup_map_of_inj_on hnd_acc
      intro a _ b _ hab
      exact (List.cons.inj hab).2
    · intro p1 _ p2 _ hne r hr1 hr2
      rcases List.mem_map.mp hr1 with ⟨q1, _, rfl⟩
      rcases List.mem_map.mp hr2 with ⟨q2, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private theorem allLocalPerms_eq_foldr_map (n : Nat) (edges : List (Nat × Nat)) :
    allLocalPerms n edges =
      ((List.range n).map fun v => perms (neighbors edges v)).foldr
        (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]] := by
  simp only [allLocalPerms, List.foldr_map]

private theorem mem_allLocalPerms_iff (n : Nat) (edges : List (Nat × Nat)) (ps : List (List Nat)) :
    ps ∈ allLocalPerms n edges ↔
      ps.length = n ∧ ∀ v, v < n → (ps.getD v []).Perm (neighbors edges v) := by
  rw [allLocalPerms_eq_foldr_map, foldr_cart_mem_clean]
  simp only [List.length_map, List.length_range]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun v hv => ?_⟩
    rcases hall v hv with ⟨x, hx, hmem⟩
    simp only [List.getElem_map, List.getElem_range] at hmem
    have hget : ps.getD v [] = x := by simp [List.getD, hx]
    rw [hget]
    exact (mem_perms_iff _ _).mp hmem
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun v hv => ?_⟩
    have hv_ps : v < ps.length := by omega
    refine ⟨ps[v]'hv_ps, List.getElem?_eq_getElem hv_ps, ?_⟩
    simp only [List.getElem_map, List.getElem_range, mem_perms_iff]
    have hget : ps.getD v [] = ps[v]'hv_ps := by
      simp [List.getD, List.getElem?_eq_getElem hv_ps]
    rw [← hget]
    exact hall v hv

private theorem allLocalPerms_nodup (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) : (allLocalPerms n edges).Nodup := by
  rw [allLocalPerms_eq_foldr_map]
  apply foldr_cart_nodup
  intro l hl
  rcases List.mem_map.mp hl with ⟨v, _, rfl⟩
  exact perms_nodup _ (neighbors_nodup n edges hv v)

/-! ### Section 2: Part 1 — Spinor Contraction Equals Neighbor-Equivalence Sum -/

private theorem prod_sum_eq_sum_foldr_cart {α β : Type} (vs : List α)
    (P : α → List β) (F : α → β → Int) :
    (vs.map fun v => ((P v).map (F v)).sum).prod =
      ((vs.foldr (fun v acc => (P v).flatMap fun p => acc.map (p :: ·)) [[]]).map fun ps =>
        ((vs.zip ps).map fun vp => F vp.1 vp.2).prod).sum := by
  induction vs with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, ih]
    rw [← int_sum_map_mul_right, int_sum_flatMap]
    congr 1
    apply list_map_congr
    intro p _
    rw [List.map_map, ← int_sum_map_mul_left]
    congr 1

private theorem fullTensorHom_eq_sum_allLocalPerms (n : Nat) (edges : List (Nat × Nat))
    (x y : Nat → Int) (A : Nat → Nat → Bool) :
    fullTensorHom n edges x y A =
      ((allLocalPerms n edges).map fun ps =>
        ((List.range n).map fun v =>
          (((neighbors edges v).zip (ps.getD v [])).map fun jp =>
            spinorHom x y jp.2 (A v jp.1)).prod).prod).sum := by
  simp only [fullTensorHom, allLocalPerms]
  have hv_eq : (List.range n).map (vertexTensorHom edges x y A) =
      (List.range n).map (fun v =>
        ((perms (neighbors edges v)).map fun p =>
          (((neighbors edges v).zip p).map fun jp => spinorHom x y jp.2 (A v jp.1)).prod).sum) := rfl
  rw [hv_eq, prod_sum_eq_sum_foldr_cart (List.range n) (fun v => perms (neighbors edges v))
        (fun v p => (((neighbors edges v).zip p).map fun jp => spinorHom x y jp.2 (A v jp.1)).prod)]
  congr 1
  apply list_map_congr
  intro ps hps
  have hlen : ps.length = n := ((mem_allLocalPerms_iff n edges ps).mp hps).1
  congr 1
  have hzip : ∀ (k : Nat) (l : List (List Nat)), k + l.length = n →
      (((List.range' k l.length).zip l).map fun vp =>
        (((neighbors edges vp.1).zip vp.2).map fun jp => spinorHom x y jp.2 (A vp.1 jp.1)).prod) =
      ((List.range' k l.length).map fun v =>
        (((neighbors edges v).zip (l.getD (v - k) [])).map fun jp =>
          spinorHom x y jp.2 (A v jp.1)).prod) := by
    intro k l
    induction l generalizing k with
    | nil => intro _; rfl
    | cons p qs ihl =>
      intro hk
      simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons,
                 Nat.sub_self, List.getD_cons_zero]
      congr 1
      have hk' : (k + 1) + qs.length = n := by simp only [List.length_cons] at hk; omega
      rw [ihl (k + 1) hk']
      apply list_map_congr
      intro v hv
      have hvk : k + 1 ≤ v := (List.mem_range'_1.mp hv).1
      have hsub : v - k = (v - (k + 1)) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
  have h0 := hzip 0 ps (by omega)
  simp only [Nat.sub_zero, ← List.range_eq_range', hlen] at h0
  exact h0

private theorem prod_range_update (n : Nat) (i : Nat) (hi : i < n) (c : Int) (f : Nat → Int) :
    ((List.range n).map fun v => if v == i then c * f v else f v).prod =
      c * ((List.range n).map f).prod := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, int_prod_append,
               List.prod_cons, List.prod_nil, Int.mul_one]
    by_cases h : n = i
    · subst h
      have hleft : (List.range n).map (fun v => if (v == n) = true then c * f v else f v) =
          (List.range n).map f := by
        apply list_map_congr
        intro v hv
        have hlt : v < n := List.mem_range.mp hv
        simp [beq_false_of_ne (by omega : v ≠ n)]
      rw [hleft]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [← Int.mul_assoc, Int.mul_comm ((List.range n).map f).prod c, Int.mul_assoc]
    · have hlt : i < n := by omega
      rw [ih hlt, beq_false_of_ne h]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_assoc]

private theorem vertex_prod_eq_edge_prod (n : Nat) (edges : List (Nat × Nat))
    (hrng : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (G : Nat → Nat → Int) :
    ((List.range n).map fun v => ((neighbors edges v).map (G v)).prod).prod =
      (edges.map fun e => G e.1 e.2 * G e.2 e.1).prod := by
  induction edges with
  | nil =>
    simp [neighbors, int_prod_map_const, Int.one_pow]
  | cons e rest ih =>
    rcases hrng e (List.mem_cons_self ..) with ⟨hi, hj, hne⟩
    have ih' := ih (fun e' he' => hrng e' (List.mem_cons_of_mem _ he'))
    simp only [List.map_cons, List.prod_cons, ← ih']
    have hstep1 :
        ((List.range n).map fun v => ((neighbors (e :: rest) v).map (G v)).prod) =
        ((List.range n).map fun v =>
          if v == e.1 then G e.1 e.2 * ((neighbors rest v).map (G v)).prod
          else if v == e.2 then G e.2 e.1 * ((neighbors rest v).map (G v)).prod
          else ((neighbors rest v).map (G v)).prod) := by
      apply list_map_congr
      intro v _
      simp only [neighbors, List.filterMap_cons]
      by_cases h1 : e.1 = v
      · subst h1
        simp
      · have hb1 : (e.1 == v) = false := beq_false_of_ne h1
        have hb1' : (v == e.1) = false := beq_false_of_ne (fun h => h1 h.symm)
        by_cases h2 : e.2 = v
        · subst h2
          simp [hb1, hb1']
        · have hb2 : (e.2 == v) = false := beq_false_of_ne h2
          have hb2' : (v == e.2) = false := beq_false_of_ne (fun h => h2 h.symm)
          simp [hb1, hb1', hb2, hb2']
    rw [hstep1]
    let f2 : Nat → Int := fun v =>
      if v == e.2 then G e.2 e.1 * ((neighbors rest v).map (G v)).prod
      else ((neighbors rest v).map (G v)).prod
    have hrew : ((List.range n).map fun v =>
        if v == e.1 then G e.1 e.2 * ((neighbors rest v).map (G v)).prod
        else if v == e.2 then G e.2 e.1 * ((neighbors rest v).map (G v)).prod
        else ((neighbors rest v).map (G v)).prod) =
        ((List.range n).map fun v => if v == e.1 then G e.1 e.2 * f2 v else f2 v) := by
      apply list_map_congr
      intro v _
      by_cases h1 : v = e.1
      · subst h1
        simp only [f2, beq_self_eq_true, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      · simp only [f2, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
    rw [hrew, prod_range_update n e.1 hi (G e.1 e.2) f2,
        prod_range_update n e.2 hj (G e.2 e.1), Int.mul_assoc]

private theorem sum_allEdgeAssignments_prod (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (f : Nat → Nat → Bool → Int) :
    ((allEdgeAssignments edges).map fun A =>
      omegaProd edges A *
        (edges.map fun e => f e.1 e.2 (A e.1 e.2) * f e.2 e.1 (A e.2 e.1)).prod).sum =
      (edges.map fun e => f e.1 e.2 false * f e.2 e.1 true -
        f e.1 e.2 true * f e.2 e.1 false).prod := by
  rcases hv with ⟨hnd, hrng, hno_opp⟩
  induction edges with
  | nil => simp [allEdgeAssignments, omegaProd]
  | cons e rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨he_not_in, hnd_rest⟩
    have hrng_e := hrng e (List.mem_cons_self ..)
    have hrng_rest : ∀ e' ∈ rest, e'.1 < n ∧ e'.2 < n ∧ e'.1 ≠ e'.2 :=
      fun e' he' => hrng e' (List.mem_cons_of_mem _ he')
    have hno_opp_rest : ∀ e' ∈ rest, (e'.2, e'.1) ∉ rest :=
      fun e' he' hmem => hno_opp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hmem)
    have he_opp_not_in : (e.2, e.1) ∉ rest :=
      fun hmem => hno_opp e (List.mem_cons_self ..) (List.mem_cons_of_mem _ hmem)
    have ih' := ih hnd_rest hrng_rest hno_opp_rest
    rcases e with ⟨i, j⟩
    simp only at hrng_e he_not_in he_opp_not_in
    have hne : i ≠ j := hrng_e.2.2
    simp only [allEdgeAssignments, int_sum_flatMap]
    have hinner : ∀ A : Nat → Nat → Bool,
        (([(false, false), (false, true), (true, false), (true, true)].map fun ab =>
          fun u v =>
            if u == i && v == j then ab.1
            else if u == j && v == i then ab.2
            else A u v).map fun A' =>
          omegaProd ((i, j) :: rest) A' *
            (((i, j) :: rest).map fun e' => f e'.1 e'.2 (A' e'.1 e'.2) * f e'.2 e'.1 (A' e'.2 e'.1)).prod).sum =
        (f i j false * f j i true - f i j true * f j i false) *
          (omegaProd rest A *
            (rest.map fun e' => f e'.1 e'.2 (A e'.1 e'.2) * f e'.2 e'.1 (A e'.2 e'.1)).prod) := by
      intro A
      have hrest_eq : ∀ (a b : Bool),
          let A' : Nat → Nat → Bool := fun u v =>
            if u == i && v == j then a else if u == j && v == i then b else A u v
          omegaProd rest A' = omegaProd rest A ∧
          (rest.map fun e' => f e'.1 e'.2 (A' e'.1 e'.2) * f e'.2 e'.1 (A' e'.2 e'.1)) =
            (rest.map fun e' => f e'.1 e'.2 (A e'.1 e'.2) * f e'.2 e'.1 (A e'.2 e'.1)) := by
        intro a b
        have hpt : ∀ e' ∈ rest,
            (if e'.1 == i && e'.2 == j then a else if e'.1 == j && e'.2 == i then b else A e'.1 e'.2) = A e'.1 e'.2 ∧
            (if e'.2 == i && e'.1 == j then a else if e'.2 == j && e'.1 == i then b else A e'.2 e'.1) = A e'.2 e'.1 := by
          intro e' he'
          rcases e' with ⟨u, v⟩
          have h1 : ¬ (u = i ∧ v = j) := fun ⟨hu, hv⟩ => he_not_in (hu ▸ hv ▸ he')
          have h2 : ¬ (u = j ∧ v = i) := fun ⟨hu, hv⟩ => he_opp_not_in (hu ▸ hv ▸ he')
          have hb1 : (u == i && v == j) = false := by
            by_cases hu : u = i
            · subst hu; simp [beq_false_of_ne (fun hv => h1 ⟨rfl, hv⟩)]
            · simp [beq_false_of_ne hu]
          have hb2 : (u == j && v == i) = false := by
            by_cases hu : u = j
            · subst hu; simp [beq_false_of_ne (fun hv => h2 ⟨rfl, hv⟩)]
            · simp [beq_false_of_ne hu]
          have hb3 : (v == i && u == j) = false := by
            by_cases hv : v = i
            · subst hv; simp [beq_false_of_ne (fun hu => h2 ⟨hu, rfl⟩)]
            · simp [beq_false_of_ne hv]
          have hb4 : (v == j && u == i) = false := by
            by_cases hv : v = j
            · subst hv; simp [beq_false_of_ne (fun hu => h1 ⟨hu, rfl⟩)]
            · simp [beq_false_of_ne hv]
          simp [hb1, hb2, hb3, hb4]
        constructor
        · simp only [omegaProd]
          congr 1
          apply list_map_congr
          intro e' he'
          rcases hpt e' he' with ⟨hA1, hA2⟩
          rw [hA1, hA2]
        · apply list_map_congr
          intro e' he'
          rcases hpt e' he' with ⟨hA1, hA2⟩
          dsimp only
          rw [hA1, hA2]
      have hji : (j == i && i == j) = false := by simp [beq_false_of_ne hne.symm]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                 omegaProd, List.prod_cons, beq_self_eq_true, Bool.and_self,
                 ↓reduceIte, hji, Bool.false_eq_true]
      rcases hrest_eq false true with ⟨h1o, h1m⟩
      rcases hrest_eq true false with ⟨h2o, h2m⟩
      simp only [omegaProd] at h1o h2o
      rw [h1o, h1m, h2o, h2m]
      have ho00 : omegaForm false false = 0 := rfl
      have ho01 : omegaForm false true = 1 := rfl
      have ho10 : omegaForm true false = -1 := rfl
      have ho11 : omegaForm true true = 0 := rfl
      rw [ho00, ho01, ho10, ho11]
      simp only [Int.zero_mul, Int.zero_add, Int.add_zero, Int.one_mul, Int.neg_mul]
      have halg : ∀ (u v p q : Int),
          p * (u * q) + -(p * (v * q)) = (u - v) * (p * q) := by
        intro u v p q
        have h1 : p * (u * q) = u * (p * q) := by rw [← Int.mul_assoc, Int.mul_comm p u, Int.mul_assoc]
        have h2 : p * (v * q) = v * (p * q) := by rw [← Int.mul_assoc, Int.mul_comm p v, Int.mul_assoc]
        rw [h1, h2, ← Int.sub_eq_add_neg, ← Int.sub_mul]
      exact halg _ _ _ _
    rw [list_map_congr (fun A _ => hinner A), int_sum_map_mul_left, ih']
    simp only [List.map_cons, List.prod_cons]

private theorem part1_spinor_eq_perm (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (x y : Nat → Int) :
    spinorIGHom n edges x y = permIGHom n edges x y := by
  simp only [spinorIGHom]
  have h1 :
      ((allEdgeAssignments edges).map fun A => omegaProd edges A * fullTensorHom n edges x y A).sum =
      ((allEdgeAssignments edges).map fun A =>
        ((allLocalPerms n edges).map fun ps =>
          omegaProd edges A *
            (edges.map fun e =>
              spinorHom x y (applyLocalPerm edges ps e.1 e.2) (A e.1 e.2) *
              spinorHom x y (applyLocalPerm edges ps e.2 e.1) (A e.2 e.1)).prod).sum).sum := by
    congr 1
    apply list_map_congr
    intro A _
    rw [fullTensorHom_eq_sum_allLocalPerms, ← int_sum_map_mul_left]
    congr 1
    apply list_map_congr
    intro ps hps
    congr 1
    have hps_spec := (mem_allLocalPerms_iff n edges ps).mp hps
    have hv_eq :
        ((List.range n).map fun v =>
          (((neighbors edges v).zip (ps.getD v [])).map fun jp =>
            spinorHom x y jp.2 (A v jp.1)).prod) =
        ((List.range n).map fun v =>
          ((neighbors edges v).map fun j =>
            spinorHom x y (applyLocalPerm edges ps v j) (A v j)).prod) := by
      apply list_map_congr
      intro v hv_mem
      have hvn : v < n := List.mem_range.mp hv_mem
      have hnd_v := neighbors_nodup n edges hv v
      have hlen_v : (neighbors edges v).length = (ps.getD v []).length :=
        (hps_spec.2 v hvn).length_eq.symm
      congr 1
      have hzip_map : ∀ (ks vs : List Nat), ks.Nodup → ks.length = vs.length →
          ((ks.zip vs).map fun jp => spinorHom x y jp.2 (A v jp.1)) =
          (ks.map fun j => spinorHom x y (lookupAssoc (ks.zip vs) j) (A v j)) := by
        intro ks vs hnd_k hlen_k
        have hstep : ∀ (p : Nat × Nat), p ∈ ks.zip vs →
            spinorHom x y p.2 (A v p.1) = spinorHom x y (lookupAssoc (ks.zip vs) p.1) (A v p.1) := by
          intro p hp
          rw [lookupAssoc_zip_of_nodup ks vs hnd_k hlen_k p.1 p.2 hp]
        rw [list_map_congr hstep]
        have hfst : (ks.zip vs).map Prod.fst = ks := by
          clear hstep hnd_k
          induction ks generalizing vs with
          | nil => rfl
          | cons a as ihk =>
            cases vs with
            | nil => simp at hlen_k
            | cons b bs =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen_k
              simp [ihk bs hlen_k]
        have hmap : ((ks.zip vs).map Prod.fst).map (fun j => spinorHom x y (lookupAssoc (ks.zip vs) j) (A v j)) =
            (ks.zip vs).map (fun p => spinorHom x y (lookupAssoc (ks.zip vs) p.1) (A v p.1)) := by
          rw [List.map_map]
          rfl
        rw [← hmap, hfst]
      exact hzip_map (neighbors edges v) (ps.getD v []) hnd_v hlen_v
    rw [hv_eq]
    exact vertex_prod_eq_edge_prod n edges hv.2.1 (fun v j => spinorHom x y (applyLocalPerm edges ps v j) (A v j))
  rw [h1, int_sum_map_swap]
  simp only [permIGHom]
  congr 1
  apply list_map_congr
  intro ps _
  have hcontr := sum_allEdgeAssignments_prod n edges hv
    (fun v j b => spinorHom x y (applyLocalPerm edges ps v j) b)
  simp only [spinorHom] at hcontr
  exact hcontr

/-! ### Section 3: Part 2 — Orientation, Homogeneity, Translation, GL_2/SL_2, Projective Scaling -/

private theorem neighbors_flip_edge (pre : List (Nat × Nat)) (i j : Nat)
    (post : List (Nat × Nat)) (v : Nat) :
    neighbors (pre ++ (j, i) :: post) v = neighbors (pre ++ (i, j) :: post) v := by
  simp only [neighbors, List.filterMap_append, List.filterMap_cons]
  congr 1
  by_cases hi : i = v
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp [beq_false_of_ne hj]
  · by_cases hj : j = v
    · subst hj; simp [beq_false_of_ne hi]
    · simp [beq_false_of_ne hi, beq_false_of_ne hj]

private theorem part2_flip_edge (n : Nat) (pre : List (Nat × Nat)) (i j : Nat)
    (post : List (Nat × Nat)) (hv : isValidGraph n (pre ++ (i, j) :: post))
    (x y : Nat → Int) :
    spinorIGHom n (pre ++ (j, i) :: post) x y = - spinorIGHom n (pre ++ (i, j) :: post) x y := by
  have hv' : isValidGraph n (pre ++ (j, i) :: post) := by
    rcases hv with ⟨hnd, hrng, hno_opp⟩
    have hij_rng := hrng (i, j) (List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append] at hnd ⊢
      rcases hnd with ⟨hnd1, hnd2, hdisj⟩
      rw [List.nodup_cons] at hnd2 ⊢
      rcases hnd2 with ⟨hij_post, hnd_post⟩
      refine ⟨hnd1, ⟨?_, hnd_post⟩, ?_⟩
      · intro hmem
        exact hno_opp (i, j) (List.mem_append_right _ (List.mem_cons_self ..))
          (List.mem_append_right _ (List.mem_cons_of_mem _ hmem))
      · intro e1 he1 e2 he2 heq
        subst heq
        simp only [List.mem_cons] at he2
        rcases he2 with rfl | hpost
        · exact hno_opp (i, j) (List.mem_append_right _ (List.mem_cons_self ..))
            (List.mem_append_left _ he1)
        · exact hdisj e1 he1 e1 (List.mem_cons_of_mem _ hpost) rfl
    · intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with h1 | rfl | h2
      · exact hrng e (List.mem_append_left _ h1)
      · exact ⟨hij_rng.2.1, hij_rng.1, hij_rng.2.2.symm⟩
      · exact hrng e (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    · intro e he hmem
      simp only [List.mem_append, List.mem_cons] at he hmem
      rcases he with h1 | rfl | h2
      · rcases hmem with m1 | hm | m2
        · exact hno_opp e (List.mem_append_left _ h1) (List.mem_append_left _ m1)
        · have heq : e = (i, j) := by cases e; simp only [Prod.mk.injEq] at hm; exact Prod.ext hm.2 hm.1
          subst heq
          rw [List.nodup_append] at hnd
          exact hnd.2.2 (i, j) h1 (i, j) (List.mem_cons_self ..) rfl
        · exact hno_opp e (List.mem_append_left _ h1) (List.mem_append_right _ (List.mem_cons_of_mem _ m2))
      · rcases hmem with m1 | hm | m2
        · rw [List.nodup_append] at hnd
          exact hnd.2.2 (i, j) m1 (i, j) (List.mem_cons_self ..) rfl
        · simp only [Prod.mk.injEq] at hm; exact hij_rng.2.2 hm.1
        · rw [List.nodup_append] at hnd
          rw [List.nodup_cons] at hnd
          exact hnd.2.1.1 m2
      · rcases hmem with m1 | hm | m2
        · exact hno_opp e (List.mem_append_right _ (List.mem_cons_of_mem _ h2)) (List.mem_append_left _ m1)
        · have heq : e = (i, j) := by cases e; simp only [Prod.mk.injEq] at hm; exact Prod.ext hm.2 hm.1
          subst heq
          rw [List.nodup_append] at hnd
          rw [List.nodup_cons] at hnd
          exact hnd.2.1.1 h2
        · exact hno_opp e (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
            (List.mem_append_right _ (List.mem_cons_of_mem _ m2))
  rw [part1_spinor_eq_perm n _ hv', part1_spinor_eq_perm n _ hv]
  simp only [permIGHom]
  have halp : allLocalPerms n (pre ++ (j, i) :: post) = allLocalPerms n (pre ++ (i, j) :: post) := by
    simp only [allLocalPerms]
    congr 1
    funext v acc
    rw [neighbors_flip_edge]
  have happ : ∀ ps v u, applyLocalPerm (pre ++ (j, i) :: post) ps v u =
      applyLocalPerm (pre ++ (i, j) :: post) ps v u := by
    intro ps v u
    simp only [applyLocalPerm, neighbors_flip_edge]
  rw [halp, ← int_sum_map_neg]
  congr 1
  apply list_map_congr
  intro ps _
  simp only [happ, List.map_append, List.map_cons, int_prod_append, List.prod_cons]
  have hneg :
      x (applyLocalPerm (pre ++ (i, j) :: post) ps j i) *
        y (applyLocalPerm (pre ++ (i, j) :: post) ps i j) -
      y (applyLocalPerm (pre ++ (i, j) :: post) ps j i) *
        x (applyLocalPerm (pre ++ (i, j) :: post) ps i j) =
      - (x (applyLocalPerm (pre ++ (i, j) :: post) ps i j) *
          y (applyLocalPerm (pre ++ (i, j) :: post) ps j i) -
        y (applyLocalPerm (pre ++ (i, j) :: post) ps i j) *
          x (applyLocalPerm (pre ++ (i, j) :: post) ps j i)) := by
    rw [Int.mul_comm (x (applyLocalPerm (pre ++ (i, j) :: post) ps j i)),
        Int.mul_comm (y (applyLocalPerm (pre ++ (i, j) :: post) ps j i)),
        Int.neg_sub]
  rw [hneg, Int.neg_mul, Int.mul_neg]

private theorem gl2_det_identity (a b c d x1 y1 x2 y2 : Int) :
    (a * x1 + b * y1) * (c * x2 + d * y2) - (c * x1 + d * y1) * (a * x2 + b * y2) =
      (a * d - b * c) * (x1 * y2 - y1 * x2) := by
  have h1 : (a * x1 + b * y1) * (c * x2 + d * y2) =
      a * c * (x1 * x2) + a * d * (x1 * y2) + b * c * (y1 * x2) + b * d * (y1 * y2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * x1 * (c * x2) = a * c * (x1 * x2) := by
      rw [Int.mul_assoc, Int.mul_left_comm x1 c x2, ← Int.mul_assoc]
    have e2 : a * x1 * (d * y2) = a * d * (x1 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm x1 d y2, ← Int.mul_assoc]
    have e3 : b * y1 * (c * x2) = b * c * (y1 * x2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y1 c x2, ← Int.mul_assoc]
    have e4 : b * y1 * (d * y2) = b * d * (y1 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y1 d y2, ← Int.mul_assoc]
    rw [e1, e2, e3, e4]; omega
  have h2 : (c * x1 + d * y1) * (a * x2 + b * y2) =
      a * c * (x1 * x2) + b * c * (x1 * y2) + a * d * (y1 * x2) + b * d * (y1 * y2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : c * x1 * (a * x2) = a * c * (x1 * x2) := by
      rw [Int.mul_assoc, Int.mul_left_comm x1 a x2, ← Int.mul_assoc, Int.mul_comm c a]
    have e2 : c * x1 * (b * y2) = b * c * (x1 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm x1 b y2, ← Int.mul_assoc, Int.mul_comm c b]
    have e3 : d * y1 * (a * x2) = a * d * (y1 * x2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y1 a x2, ← Int.mul_assoc, Int.mul_comm d a]
    have e4 : d * y1 * (b * y2) = b * d * (y1 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y1 b y2, ← Int.mul_assoc, Int.mul_comm d b]
    rw [e1, e2, e3, e4]; omega
  have h3 : (a * d - b * c) * (x1 * y2 - y1 * x2) =
      a * d * (x1 * y2) - a * d * (y1 * x2) - b * c * (x1 * y2) + b * c * (y1 * x2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, h2, h3]
  omega

private theorem part2_gl2 (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (a b c d : Int) (x y : Nat → Int) :
    spinorIGHom n edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
      (a * d - b * c) ^ edges.length * spinorIGHom n edges x y ∧
    jGraphHom edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
      (a * d - b * c) ^ edges.length * jGraphHom edges x y := by
  constructor
  · rw [part1_spinor_eq_perm n edges hv, part1_spinor_eq_perm n edges hv]
    simp only [permIGHom]
    rw [← int_sum_map_mul_left]
    congr 1
    apply list_map_congr
    intro ps _
    have hcongr :
        (edges.map fun e =>
          (a * x (applyLocalPerm edges ps e.1 e.2) + b * y (applyLocalPerm edges ps e.1 e.2)) *
            (c * x (applyLocalPerm edges ps e.2 e.1) + d * y (applyLocalPerm edges ps e.2 e.1)) -
          (c * x (applyLocalPerm edges ps e.1 e.2) + d * y (applyLocalPerm edges ps e.1 e.2)) *
            (a * x (applyLocalPerm edges ps e.2 e.1) + b * y (applyLocalPerm edges ps e.2 e.1))) =
        (edges.map fun e =>
          (a * d - b * c) *
            (x (applyLocalPerm edges ps e.1 e.2) * y (applyLocalPerm edges ps e.2 e.1) -
              y (applyLocalPerm edges ps e.1 e.2) * x (applyLocalPerm edges ps e.2 e.1))) := by
      apply list_map_congr
      intro e _
      exact gl2_det_identity a b c d _ _ _ _
    rw [hcongr, int_prod_map_mul, int_prod_map_const]
  · simp only [jGraphHom]
    have hcongr :
        (edges.map fun e =>
          (a * x e.1 + b * y e.1) * (c * x e.2 + d * y e.2) -
          (c * x e.1 + d * y e.1) * (a * x e.2 + b * y e.2)) =
        (edges.map fun e => (a * d - b * c) * (x e.1 * y e.2 - y e.1 * x e.2)) := by
      apply list_map_congr
      intro e _
      exact gl2_det_identity a b c d _ _ _ _
    rw [hcongr, int_prod_map_mul, int_prod_map_const]

private theorem part2_homog_trans (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (c t : Int) (x : Nat → Int) :
    spinorIG n edges (fun v => c * x v) = c ^ edges.length * spinorIG n edges x ∧
    spinorIG n edges (fun v => x v + t) = spinorIG n edges x := by
  constructor
  · have h := (part2_gl2 n edges hv 1 0 0 c (fun _ => 1) x).1
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero] at h
    exact h
  · have h := (part2_gl2 n edges hv 1 0 t 1 (fun _ => 1) x).1
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.mul_one, Int.sub_zero, Int.one_pow] at h
    have hfun : (fun v => t + x v) = (fun v => x v + t) := by funext v; omega
    rw [hfun] at h
    exact h

private theorem part2_projective_scaling (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (lam x y : Nat → Int) :
    spinorIGHom n edges (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
        spinorIGHom n edges x y ∧
    jGraphHom edges (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
        jGraphHom edges x y := by
  have hscale_factor :
      (edges.map fun e => lam e.1 * lam e.2).prod =
        ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod := by
    rw [← vertex_prod_eq_edge_prod n edges hv.2.1 (fun v _ => lam v)]
    congr 1
    apply list_map_congr
    intro v _
    exact int_prod_map_const (neighbors edges v) (lam v)
  have hfactor : ∀ (l1 l2 x1 y1 x2 y2 : Int),
      (l1 * x1) * (l2 * y2) - (l1 * y1) * (l2 * x2) = (l1 * l2) * (x1 * y2 - y1 * x2) := by
    intro l1 l2 x1 y1 x2 y2
    rw [Int.mul_sub]
    have e1 : l1 * x1 * (l2 * y2) = l1 * l2 * (x1 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm x1 l2 y2, ← Int.mul_assoc]
    have e2 : l1 * y1 * (l2 * x2) = l1 * l2 * (y1 * x2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y1 l2 x2, ← Int.mul_assoc]
    rw [e1, e2]
  constructor
  · rw [part1_spinor_eq_perm n edges hv, part1_spinor_eq_perm n edges hv]
    simp only [permIGHom]
    rw [← int_sum_map_mul_left]
    congr 1
    apply list_map_congr
    intro ps hps
    have hps_spec := (mem_allLocalPerms_iff n edges ps).mp hps
    have hrew :
        (edges.map fun e =>
          lam (applyLocalPerm edges ps e.1 e.2) * x (applyLocalPerm edges ps e.1 e.2) *
            (lam (applyLocalPerm edges ps e.2 e.1) * y (applyLocalPerm edges ps e.2 e.1)) -
          lam (applyLocalPerm edges ps e.1 e.2) * y (applyLocalPerm edges ps e.1 e.2) *
            (lam (applyLocalPerm edges ps e.2 e.1) * x (applyLocalPerm edges ps e.2 e.1))) =
        (edges.map fun e =>
          (lam (applyLocalPerm edges ps e.1 e.2) * lam (applyLocalPerm edges ps e.2 e.1)) *
            (x (applyLocalPerm edges ps e.1 e.2) * y (applyLocalPerm edges ps e.2 e.1) -
              y (applyLocalPerm edges ps e.1 e.2) * x (applyLocalPerm edges ps e.2 e.1))) := by
      apply list_map_congr
      intro e _
      exact hfactor _ _ _ _ _ _
    rw [hrew, int_prod_map_mul]
    congr 1
    rw [← vertex_prod_eq_edge_prod n edges hv.2.1 (fun v j => lam (applyLocalPerm edges ps v j))]
    have hperm_v :
        ((List.range n).map fun v => ((neighbors edges v).map fun j => lam (applyLocalPerm edges ps v j)).prod) =
        ((List.range n).map fun v => ((neighbors edges v).map lam).prod) := by
      apply list_map_congr
      intro v hv_mem
      have hvn : v < n := List.mem_range.mp hv_mem
      have hnd_v := neighbors_nodup n edges hv v
      have hperm := hps_spec.2 v hvn
      have hmap_eq : ((neighbors edges v).map fun j => lam (applyLocalPerm edges ps v j)) =
          (ps.getD v []).map lam := by
        have hcomp : ((neighbors edges v).map fun j => lam (applyLocalPerm edges ps v j)) =
            ((neighbors edges v).map (applyLocalPerm edges ps v)).map lam := by
          rw [List.map_map]
          rfl
        have hmap_ap : (neighbors edges v).map (applyLocalPerm edges ps v) = ps.getD v [] :=
          map_lookupAssoc_zip (neighbors edges v) (ps.getD v []) hnd_v hperm.length_eq.symm
        rw [hcomp, hmap_ap]
      rw [hmap_eq]
      exact int_prod_map_perm hperm lam
    rw [hperm_v, vertex_prod_eq_edge_prod n edges hv.2.1 (fun _ j => lam j)]
    have hcomm : (edges.map fun e => lam e.2 * lam e.1) = (edges.map fun e => lam e.1 * lam e.2) := by
      apply list_map_congr
      intro e _
      exact Int.mul_comm _ _
    rw [hcomm, hscale_factor]
  · simp only [jGraphHom]
    have hrew :
        (edges.map fun e =>
          lam e.1 * x e.1 * (lam e.2 * y e.2) - lam e.1 * y e.1 * (lam e.2 * x e.2)) =
        (edges.map fun e => (lam e.1 * lam e.2) * (x e.1 * y e.2 - y e.1 * x e.2)) := by
      apply list_map_congr
      intro e _
      exact hfactor _ _ _ _ _ _
    rw [hrew, int_prod_map_mul, hscale_factor]

/-! ### Section 4: Part 3 — Universal Graph Automorphism Covariance -/

private theorem neighbors_auto_perm (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (σ σInv : Nat → Nat)
    (hauto : isGraphAuto n edges σ σInv) (v : Nat) (hvn : v < n) :
    ((neighbors edges v).map σ).Perm (neighbors edges (σ v)) := by
  have hnl : ∀ e ∈ edges, e.1 ≠ e.2 := fun e he => (hv.2.1 e he).2.2
  have hnd1 := neighbors_nodup n edges hv v
  have hnd2 := neighbors_nodup n edges hv (σ v)
  apply nodup_bij_perm (neighbors edges v) (neighbors edges (σ v)) hnd1 hnd2 σ σInv
  · intro u hu
    have hu_edge := (mem_neighbors_iff edges v u hnl).mp hu
    have hun : u < n := by
      rcases hu_edge with hm | hm
      · exact (hv.2.1 (v, u) hm).2.1
      · exact (hv.2.1 (u, v) hm).1
    refine ⟨?_, (hauto.1 u hun).2.2.1⟩
    rw [mem_neighbors_iff edges (σ v) (σ u) hnl]
    exact (hauto.2 v u hvn hun).mp hu_edge
  · intro w hw
    have hw_edge := (mem_neighbors_iff edges (σ v) w hnl).mp hw
    have hwn : w < n := by
      rcases hw_edge with hm | hm
      · exact (hv.2.1 (σ v, w) hm).2.1
      · exact (hv.2.1 (w, σ v) hm).1
    have hsinv_w : σInv w < n := (hauto.1 w hwn).2.1
    have hsw : σ (σInv w) = w := (hauto.1 w hwn).2.2.2
    refine ⟨?_, hsw⟩
    rw [mem_neighbors_iff edges v (σInv w) hnl]
    apply (hauto.2 v (σInv w) hvn hsinv_w).mpr
    rw [hsw]
    exact hw_edge

private def conjPerms (n : Nat) (edges : List (Nat × Nat)) (σ σInv : Nat → Nat)
    (ps : List (List Nat)) : List (List Nat) :=
  (List.range n).map fun w =>
    (neighbors edges w).map fun u => σ (applyLocalPerm edges ps (σInv w) (σInv u))

private theorem applyLocalPerm_conjPerms (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (σ σInv : Nat → Nat) (ps : List (List Nat))
    (w u : Nat) (hwn : w < n) (hu : u ∈ neighbors edges w) :
    applyLocalPerm edges (conjPerms n edges σ σInv ps) w u =
      σ (applyLocalPerm edges ps (σInv w) (σInv u)) := by
  have hget : (conjPerms n edges σ σInv ps).getD w [] =
      (neighbors edges w).map fun u' => σ (applyLocalPerm edges ps (σInv w) (σInv u')) := by
    simp only [conjPerms]
    simp [List.getD, List.getElem?_map, List.getElem?_range hwn]
  simp only [applyLocalPerm]
  rw [hget]
  have hnd := neighbors_nodup n edges hv w
  have hlen : (neighbors edges w).length =
      ((neighbors edges w).map fun u' => σ (applyLocalPerm edges ps (σInv w) (σInv u'))).length := by
    simp
  have hmem : (u, σ (applyLocalPerm edges ps (σInv w) (σInv u))) ∈
      (neighbors edges w).zip
        ((neighbors edges w).map fun u' => σ (applyLocalPerm edges ps (σInv w) (σInv u'))) := by
    have hzip_map : ∀ (l : List Nat) (f : Nat → Nat),
        l.zip (l.map f) = l.map (fun a => (a, f a)) := by
      intro l f
      induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    rw [hzip_map]
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  exact lookupAssoc_zip_of_nodup _ _ hnd hlen u _ hmem

private theorem conjPerms_mem (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (σ σInv : Nat → Nat)
    (hauto : isGraphAuto n edges σ σInv) (ps : List (List Nat))
    (hps : ps ∈ allLocalPerms n edges) :
    conjPerms n edges σ σInv ps ∈ allLocalPerms n edges := by
  have hps_spec := (mem_allLocalPerms_iff n edges ps).mp hps
  rw [mem_allLocalPerms_iff]
  refine ⟨by simp [conjPerms], ?_⟩
  intro w hwn
  have hget : (conjPerms n edges σ σInv ps).getD w [] =
      (neighbors edges w).map fun u => σ (applyLocalPerm edges ps (σInv w) (σInv u)) := by
    simp [conjPerms, List.getD, List.getElem?_map, List.getElem?_range hwn]
  rw [hget]
  have hsw : σInv w < n := (hauto.1 w hwn).2.1
  have hssw : σ (σInv w) = w := (hauto.1 w hwn).2.2.2
  have hperm_nbrs : ((neighbors edges (σInv w)).map σ).Perm (neighbors edges w) := by
    have hp := neighbors_auto_perm n edges hv σ σInv hauto (σInv w) hsw
    rw [hssw] at hp
    exact hp
  have hperm_inv : ((neighbors edges w).map σInv).Perm (neighbors edges (σInv w)) := by
    have hp1 := hperm_nbrs.symm.map σInv
    rw [List.map_map] at hp1
    have hid : (neighbors edges (σInv w)).map (σInv ∘ σ) = neighbors edges (σInv w) := by
      have hc : (neighbors edges (σInv w)).map (σInv ∘ σ) = (neighbors edges (σInv w)).map id := by
        apply list_map_congr
        intro u hu
        have hnl : ∀ e ∈ edges, e.1 ≠ e.2 := fun e he => (hv.2.1 e he).2.2
        have hun : u < n := by
          rcases (mem_neighbors_iff edges (σInv w) u hnl).mp hu with hm | hm
          · exact (hv.2.1 (σInv w, u) hm).2.1
          · exact (hv.2.1 (u, σInv w) hm).1
        exact (hauto.1 u hun).2.2.1
      rw [hc, List.map_id]
    rw [hid] at hp1
    exact hp1
  have h1 :
      ((neighbors edges w).map fun u => σ (applyLocalPerm edges ps (σInv w) (σInv u))).Perm
      ((neighbors edges (σInv w)).map fun u => σ (applyLocalPerm edges ps (σInv w) u)) := by
    have hcomp := hperm_inv.map (fun u => σ (applyLocalPerm edges ps (σInv w) u))
    rw [List.map_map] at hcomp
    exact hcomp
  have h2 :
      ((neighbors edges (σInv w)).map fun u => σ (applyLocalPerm edges ps (σInv w) u)) =
      (ps.getD (σInv w) []).map σ := by
    have hcomp : ((neighbors edges (σInv w)).map fun u => σ (applyLocalPerm edges ps (σInv w) u)) =
        ((neighbors edges (σInv w)).map (applyLocalPerm edges ps (σInv w))).map σ := by
      rw [List.map_map]; rfl
    rw [hcomp]
    congr 1
    exact map_lookupAssoc_zip (neighbors edges (σInv w)) (ps.getD (σInv w) [])
      (neighbors_nodup n edges hv (σInv w)) (hps_spec.2 (σInv w) hsw).length_eq.symm
  rw [h2] at h1
  exact h1.trans (((hps_spec.2 (σInv w) hsw).map σ).trans hperm_nbrs)

private theorem isGraphAuto_symm (n : Nat) (edges : List (Nat × Nat))
    (σ σInv : Nat → Nat) (hauto : isGraphAuto n edges σ σInv) :
    isGraphAuto n edges σInv σ := by
  refine ⟨fun v hv => ⟨(hauto.1 v hv).2.1, (hauto.1 v hv).1, (hauto.1 v hv).2.2.2, (hauto.1 v hv).2.2.1⟩, ?_⟩
  intro i j hi hj
  have h1 := hauto.2 (σInv i) (σInv j) (hauto.1 i hi).2.1 (hauto.1 j hj).2.1
  rw [(hauto.1 i hi).2.2.2, (hauto.1 j hj).2.2.2] at h1
  exact h1.symm

private theorem conjPerms_inv (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (σ σInv : Nat → Nat)
    (hauto : isGraphAuto n edges σ σInv) (ps : List (List Nat))
    (hps : ps ∈ allLocalPerms n edges) :
    conjPerms n edges σInv σ (conjPerms n edges σ σInv ps) = ps := by
  have hps_spec := (mem_allLocalPerms_iff n edges ps).mp hps
  have hnl : ∀ e ∈ edges, e.1 ≠ e.2 := fun e he => (hv.2.1 e he).2.2
  apply List.ext_getElem
  · simp [conjPerms, hps_spec.1]
  · intro v hv1 hv2
    have hvn : v < n := by simp [conjPerms] at hv1; exact hv1
    have hget_outer : (conjPerms n edges σInv σ (conjPerms n edges σ σInv ps))[v]'hv1 =
        (neighbors edges v).map fun u =>
          σInv (applyLocalPerm edges (conjPerms n edges σ σInv ps) (σ v) (σ u)) := by
      simp only [conjPerms, List.getElem_map, List.getElem_range]
    rw [hget_outer]
    have hinner :
        ((neighbors edges v).map fun u =>
          σInv (applyLocalPerm edges (conjPerms n edges σ σInv ps) (σ v) (σ u))) =
        ((neighbors edges v).map fun u => applyLocalPerm edges ps v u) := by
      apply list_map_congr
      intro u hu
      have hun : u < n := by
        rcases (mem_neighbors_iff edges v u hnl).mp hu with hm | hm
        · exact (hv.2.1 (v, u) hm).2.1
        · exact (hv.2.1 (u, v) hm).1
      have hsu_mem : σ u ∈ neighbors edges (σ v) :=
        (neighbors_auto_perm n edges hv σ σInv hauto v hvn).mem_iff.mp (List.mem_map.mpr ⟨u, hu, rfl⟩)
      rw [applyLocalPerm_conjPerms n edges hv σ σInv ps (σ v) (σ u) (hauto.1 v hvn).1 hsu_mem,
          (hauto.1 v hvn).2.2.1, (hauto.1 u hun).2.2.1]
      have hap_mem : applyLocalPerm edges ps v u ∈ neighbors edges v := by
        have hperm := hps_spec.2 v hvn
        have hmap := map_lookupAssoc_zip (neighbors edges v) (ps.getD v [])
          (neighbors_nodup n edges hv v) hperm.length_eq.symm
        have hm1 : applyLocalPerm edges ps v u ∈ ps.getD v [] := by
          rw [← hmap]
          exact List.mem_map.mpr ⟨u, hu, rfl⟩
        exact hperm.mem_iff.mp hm1
      have hap_n : applyLocalPerm edges ps v u < n := by
        rcases (mem_neighbors_iff edges v _ hnl).mp hap_mem with hm | hm
        · exact (hv.2.1 (v, _) hm).2.1
        · exact (hv.2.1 (_, v) hm).1
      exact (hauto.1 _ hap_n).2.2.1
    rw [hinner]
    have hget : ps.getD v [] = ps[v]'hv2 := by
      simp [List.getD, List.getElem?_eq_getElem hv2]
    rw [← hget]
    exact map_lookupAssoc_zip (neighbors edges v) (ps.getD v [])
      (neighbors_nodup n edges hv v) (hps_spec.2 v hvn).length_eq.symm

private theorem part3_graph_auto (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (σ σInv : Nat → Nat)
    (hauto : isGraphAuto n edges σ σInv) (x y : Nat → Int) :
    spinorIGHom n edges (fun v => x (σ v)) (fun v => y (σ v)) =
      (-1 : Int) ^ (reversedEdgesCount edges σ) * spinorIGHom n edges x y := by
  rw [part1_spinor_eq_perm n edges hv, part1_spinor_eq_perm n edges hv]
  simp only [permIGHom]
  have hauto_inv := isGraphAuto_symm n edges σ σInv hauto
  have hperm_ps : ((allLocalPerms n edges).map (conjPerms n edges σ σInv)).Perm (allLocalPerms n edges) :=
    nodup_bij_perm _ _ (allLocalPerms_nodup n edges hv) (allLocalPerms_nodup n edges hv)
      (conjPerms n edges σ σInv) (conjPerms n edges σInv σ)
      (fun ps hps => ⟨conjPerms_mem n edges hv σ σInv hauto ps hps,
                      conjPerms_inv n edges hv σ σInv hauto ps hps⟩)
      (fun ps hps => ⟨conjPerms_mem n edges hv σInv σ hauto_inv ps hps,
                      conjPerms_inv n edges hv σInv σ hauto_inv ps hps⟩)
  have hrhs_ps :
      ((allLocalPerms n edges).map fun ps =>
        (edges.map fun e =>
          x (applyLocalPerm edges ps e.1 e.2) * y (applyLocalPerm edges ps e.2 e.1) -
          y (applyLocalPerm edges ps e.1 e.2) * x (applyLocalPerm edges ps e.2 e.1)).prod).sum =
      ((allLocalPerms n edges).map fun ps =>
        (edges.map fun e =>
          x (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.1 e.2) *
            y (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.2 e.1) -
          y (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.1 e.2) *
            x (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.2 e.1)).prod).sum := by
    rw [← int_sum_map_perm hperm_ps, List.map_map]
    rfl
  rw [hrhs_ps]
  rw [← int_sum_map_mul_left]
  congr 1
  apply list_map_congr
  intro ps _
  let mapE : Nat × Nat → Nat × Nat := fun e =>
    if edges.contains (σ e.2, σ e.1) then (σ e.2, σ e.1) else (σ e.1, σ e.2)
  let mapEInv : Nat × Nat → Nat × Nat := fun e =>
    if edges.contains (σInv e.2, σInv e.1) then (σInv e.2, σInv e.1) else (σInv e.1, σInv e.2)
  have hmapE_mem : ∀ e ∈ edges,
      mapE e ∈ edges ∧ mapEInv (mapE e) = e := by
    intro e he
    rcases e with ⟨i, j⟩
    have hi : i < n := (hv.2.1 (i, j) he).1
    have hj : j < n := (hv.2.1 (i, j) he).2.1
    have hsi : σInv (σ i) = i := (hauto.1 i hi).2.2.1
    have hsj : σInv (σ j) = j := (hauto.1 j hj).2.2.1
    have hor : (σ i, σ j) ∈ edges ∨ (σ j, σ i) ∈ edges :=
      (hauto.2 i j hi hj).mp (Or.inl he)
    by_cases hrev : edges.contains (σ j, σ i) = true
    · have hm_rev : (σ j, σ i) ∈ edges := List.contains_iff_mem.mp hrev
      have hcont_ij : edges.contains (i, j) = true := List.contains_iff_mem.mpr he
      simp only [mapE, mapEInv, hrev, ↓reduceIte, hsi, hsj, hcont_ij]
      exact ⟨hm_rev, trivial⟩
    · have hrev_f : edges.contains (σ j, σ i) = false := Bool.eq_false_iff.mpr hrev
      have hm_fwd : (σ i, σ j) ∈ edges := by
        rcases hor with h | h
        · exact h
        · exact absurd (List.contains_iff_mem.mpr h) hrev
      have hnot_ji : (j, i) ∉ edges := hv.2.2 (i, j) he
      have hnot_c : edges.contains (j, i) = false := by
        cases hc : edges.contains (j, i) with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hnot_ji
      simp only [mapE, mapEInv, hrev_f, Bool.false_eq_true, ↓reduceIte, hsi, hsj, hnot_c]
      exact ⟨hm_fwd, trivial⟩
  have hmapEInv_mem : ∀ e ∈ edges,
      mapEInv e ∈ edges ∧ mapE (mapEInv e) = e := by
    intro e he
    rcases e with ⟨i, j⟩
    have hi : i < n := (hv.2.1 (i, j) he).1
    have hj : j < n := (hv.2.1 (i, j) he).2.1
    have hsi : σ (σInv i) = i := (hauto.1 i hi).2.2.2
    have hsj : σ (σInv j) = j := (hauto.1 j hj).2.2.2
    have hor : (σInv i, σInv j) ∈ edges ∨ (σInv j, σInv i) ∈ edges :=
      (hauto_inv.2 i j hi hj).mp (Or.inl he)
    by_cases hrev : edges.contains (σInv j, σInv i) = true
    · have hm_rev : (σInv j, σInv i) ∈ edges := List.contains_iff_mem.mp hrev
      have hcont_ij : edges.contains (i, j) = true := List.contains_iff_mem.mpr he
      simp only [mapE, mapEInv, hrev, ↓reduceIte, hsi, hsj, hcont_ij]
      exact ⟨hm_rev, trivial⟩
    · have hrev_f : edges.contains (σInv j, σInv i) = false := Bool.eq_false_iff.mpr hrev
      have hm_fwd : (σInv i, σInv j) ∈ edges := by
        rcases hor with h | h
        · exact h
        · exact absurd (List.contains_iff_mem.mpr h) hrev
      have hnot_ji : (j, i) ∉ edges := hv.2.2 (i, j) he
      have hnot_c : edges.contains (j, i) = false := by
        cases hc : edges.contains (j, i) with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hnot_ji
      simp only [mapE, mapEInv, hrev_f, Bool.false_eq_true, ↓reduceIte, hsi, hsj, hnot_c]
      exact ⟨hm_fwd, trivial⟩
  have hperm_edges : (edges.map mapE).Perm edges :=
    nodup_bij_perm edges edges hv.1 hv.1 mapE mapEInv hmapE_mem hmapEInv_mem
  have hnl : ∀ e ∈ edges, e.1 ≠ e.2 := fun e he => (hv.2.1 e he).2.2
  simp only [reversedEdgesCount]
  have hrhs_e :
      (edges.map fun e =>
        x (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.1 e.2) *
          y (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.2 e.1) -
        y (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.1 e.2) *
          x (applyLocalPerm edges (conjPerms n edges σ σInv ps) e.2 e.1)).prod =
      (edges.map fun e =>
        x (applyLocalPerm edges (conjPerms n edges σ σInv ps) (mapE e).1 (mapE e).2) *
          y (applyLocalPerm edges (conjPerms n edges σ σInv ps) (mapE e).2 (mapE e).1) -
        y (applyLocalPerm edges (conjPerms n edges σ σInv ps) (mapE e).1 (mapE e).2) *
          x (applyLocalPerm edges (conjPerms n edges σ σInv ps) (mapE e).2 (mapE e).1)).prod := by
    rw [← int_prod_map_perm hperm_edges, List.map_map]
    rfl
  rw [hrhs_e]
  rw [← int_prod_sign_filter edges (fun e => edges.contains (σ e.2, σ e.1)), ← int_prod_map_mul]
  congr 1
  apply list_map_congr
  intro e he
  rcases e with ⟨i, j⟩
  have hi : i < n := (hv.2.1 (i, j) he).1
  have hj : j < n := (hv.2.1 (i, j) he).2.1
  have hsi : σ i < n := (hauto.1 i hi).1
  have hsj : σ j < n := (hauto.1 j hj).1
  have hsi_inv : σInv (σ i) = i := (hauto.1 i hi).2.2.1
  have hsj_inv : σInv (σ j) = j := (hauto.1 j hj).2.2.1
  have hj_nbr : j ∈ neighbors edges i := (mem_neighbors_iff edges i j hnl).mpr (Or.inl he)
  have hi_nbr : i ∈ neighbors edges j := (mem_neighbors_iff edges j i hnl).mpr (Or.inr he)
  have hsj_nbr : σ j ∈ neighbors edges (σ i) :=
    (neighbors_auto_perm n edges hv σ σInv hauto i hi).mem_iff.mp (List.mem_map.mpr ⟨j, hj_nbr, rfl⟩)
  have hsi_nbr : σ i ∈ neighbors edges (σ j) :=
    (neighbors_auto_perm n edges hv σ σInv hauto j hj).mem_iff.mp (List.mem_map.mpr ⟨i, hi_nbr, rfl⟩)
  have hap1 : applyLocalPerm edges (conjPerms n edges σ σInv ps) (σ i) (σ j) =
      σ (applyLocalPerm edges ps i j) := by
    rw [applyLocalPerm_conjPerms n edges hv σ σInv ps (σ i) (σ j) hsi hsj_nbr, hsi_inv, hsj_inv]
  have hap2 : applyLocalPerm edges (conjPerms n edges σ σInv ps) (σ j) (σ i) =
      σ (applyLocalPerm edges ps j i) := by
    rw [applyLocalPerm_conjPerms n edges hv σ σInv ps (σ j) (σ i) hsj hsi_nbr, hsj_inv, hsi_inv]
  simp only [mapE]
  cases hc : edges.contains (σ j, σ i) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, hap1, hap2]
  | true =>
    simp only [↓reduceIte, hap1, hap2, Int.neg_mul, Int.one_mul]
    rw [Int.mul_comm (x (σ (applyLocalPerm edges ps j i))),
        Int.mul_comm (y (σ (applyLocalPerm edges ps j i))), Int.neg_sub]

/-! ### Section 5: Part 4 — Universal Disjoint Union Multiplicativity -/

private theorem neighbors_disjointUnion_left (n1 : Nat) (edges1 edges2 : List (Nat × Nat))
    (v : Nat) (hv1 : v < n1) :
    neighbors (disjointUnionEdges n1 edges1 edges2) v = neighbors edges1 v := by
  simp only [disjointUnionEdges, neighbors, List.filterMap_append]
  have hempty : (edges2.map fun e => (e.1 + n1, e.2 + n1)).filterMap
      (fun e => if e.1 == v then some e.2 else if e.2 == v then some e.1 else none) = [] := by
    induction edges2 with
    | nil => rfl
    | cons e rest ih =>
      have h1 : (e.1 + n1 == v) = false := beq_false_of_ne (by omega)
      have h2 : (e.2 + n1 == v) = false := beq_false_of_ne (by omega)
      simp only [List.map_cons, List.filterMap_cons, h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih
  rw [hempty, List.append_nil]

private theorem neighbors_disjointUnion_right (n1 : Nat) (edges1 edges2 : List (Nat × Nat))
    (hrng1 : ∀ e ∈ edges1, e.1 < n1 ∧ e.2 < n1 ∧ e.1 ≠ e.2) (w : Nat) :
    neighbors (disjointUnionEdges n1 edges1 edges2) (w + n1) =
      (neighbors edges2 w).map (· + n1) := by
  simp only [disjointUnionEdges, neighbors, List.filterMap_append]
  have hempty : edges1.filterMap
      (fun e => if e.1 == w + n1 then some e.2 else if e.2 == w + n1 then some e.1 else none) = [] := by
    induction edges1 with
    | nil => rfl
    | cons e rest ih =>
      have he := hrng1 e (List.mem_cons_self ..)
      have h1 : (e.1 == w + n1) = false := beq_false_of_ne (by omega)
      have h2 : (e.2 == w + n1) = false := beq_false_of_ne (by omega)
      simp only [List.filterMap_cons, h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun e' he' => hrng1 e' (List.mem_cons_of_mem _ he'))
  rw [hempty, List.nil_append]
  induction edges2 with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.filterMap_cons]
    by_cases h1 : e.1 = w
    · have hb1 : (e.1 == w) = true := beq_iff_eq.mpr h1
      have hb1' : (e.1 + n1 == w + n1) = true := beq_iff_eq.mpr (by omega)
      simp only [hb1, hb1', ↓reduceIte, List.map_cons]
      rw [ih]
    · have hb1 : (e.1 == w) = false := beq_false_of_ne h1
      have hb1' : (e.1 + n1 == w + n1) = false := beq_false_of_ne (by omega)
      by_cases h2 : e.2 = w
      · have hb2 : (e.2 == w) = true := beq_iff_eq.mpr h2
        have hb2' : (e.2 + n1 == w + n1) = true := beq_iff_eq.mpr (by omega)
        simp only [hb1, hb1', hb2, hb2', Bool.false_eq_true, ↓reduceIte, List.map_cons]
        rw [ih]
      · have hb2 : (e.2 == w) = false := beq_false_of_ne h2
        have hb2' : (e.2 + n1 == w + n1) = false := beq_false_of_ne (by omega)
        simp only [hb1, hb1', hb2, hb2', Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem isValidGraph_disjointUnion (n1 n2 : Nat) (edges1 edges2 : List (Nat × Nat))
    (hv1 : isValidGraph n1 edges1) (hv2 : isValidGraph n2 edges2) :
    isValidGraph (n1 + n2) (disjointUnionEdges n1 edges1 edges2) := by
  rcases hv1 with ⟨hnd1, hrng1, hno1⟩
  rcases hv2 with ⟨hnd2, hrng2, hno2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [disjointUnionEdges]
    rw [List.nodup_append]
    refine ⟨hnd1, ?_, ?_⟩
    · apply nodup_map_of_inj_on hnd2
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (by omega) (by omega)
    · intro e1 he1 e2 he2 heq
      subst heq
      rcases List.mem_map.mp he2 with ⟨e2, _, h_eq⟩
      have h1 := (hrng1 _ he1).1
      have hfst : e2.1 + n1 = e1.1 := congrArg Prod.fst h_eq
      omega
  · intro e he
    simp only [disjointUnionEdges, List.mem_append, List.mem_map] at he
    rcases he with h1 | ⟨e2, h2, rfl⟩
    · rcases hrng1 e h1 with ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
    · rcases hrng2 e2 h2 with ⟨a, b, c⟩; exact ⟨by omega, by omega, by omega⟩
  · intro e he hmem
    simp only [disjointUnionEdges, List.mem_append, List.mem_map] at he hmem
    rcases he with h1 | ⟨e2, h2, rfl⟩
    · rcases hmem with m1 | ⟨e2, _, hm2⟩
      · exact hno1 e h1 m1
      · have he1 := (hrng1 e h1).2.1
        have hfst : e2.1 + n1 = e.2 := congrArg Prod.fst hm2
        omega
    · rcases hmem with m1 | ⟨e3, h3, hm2⟩
      · have he1 := (hrng1 _ m1).1
        omega
      · simp only [Prod.mk.injEq] at hm2
        have heq : e3 = (e2.2, e2.1) := Prod.ext (by omega) (by omega)
        subst heq
        exact hno2 e2 h2 h3

private theorem lookupAssoc_map_add (ks vs : List Nat) (n1 u : Nat) :
    lookupAssoc ((ks.map (· + n1)).zip (vs.map (· + n1))) (u + n1) =
      lookupAssoc (ks.zip vs) u + n1 := by
  induction ks generalizing vs with
  | nil => simp [lookupAssoc]
  | cons a as ih =>
    cases vs with
    | nil => simp [lookupAssoc]
    | cons b bs =>
      simp only [List.map_cons, List.zip_cons_cons, lookupAssoc]
      by_cases hau : a = u
      · subst hau; simp
      · simp [beq_false_of_ne hau, beq_false_of_ne (by omega : a + n1 ≠ u + n1), ih bs]

private theorem foldr_cart_append {α : Type} (l1 l2 : List (List α)) :
    (l1 ++ l2).foldr (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]] =
      (l1.foldr (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]]).flatMap fun ps1 =>
        (l2.foldr (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]]).map (ps1 ++ ·) := by
  induction l1 with
  | nil => simp
  | cons l rest ih =>
    simp only [List.cons_append, List.foldr_cons, ih, List.flatMap_assoc]
    congr 1
    funext p
    rw [List.map_flatMap, List.flatMap_map]
    congr 1
    funext ps1
    rw [List.map_map]
    rfl

private theorem part4_disjoint_union (n1 n2 : Nat) (edges1 edges2 : List (Nat × Nat))
    (hv1 : isValidGraph n1 edges1) (hv2 : isValidGraph n2 edges2) (x y : Nat → Int) :
    spinorIGHom (n1 + n2) (disjointUnionEdges n1 edges1 edges2) x y =
      spinorIGHom n1 edges1 x y *
      spinorIGHom n2 edges2 (fun v => x (v + n1)) (fun v => y (v + n1)) := by
  have hvU := isValidGraph_disjointUnion n1 n2 edges1 edges2 hv1 hv2
  rw [part1_spinor_eq_perm _ _ hvU, part1_spinor_eq_perm _ _ hv1, part1_spinor_eq_perm _ _ hv2]
  simp only [permIGHom]
  have halp : allLocalPerms (n1 + n2) (disjointUnionEdges n1 edges1 edges2) =
      (allLocalPerms n1 edges1).flatMap fun ps1 =>
        (allLocalPerms n2 edges2).map fun ps2 => ps1 ++ ps2.map (List.map (· + n1)) := by
    rw [allLocalPerms_eq_foldr_map, allLocalPerms_eq_foldr_map, allLocalPerms_eq_foldr_map]
    rw [List.range_add, List.map_append, foldr_cart_append]
    have hleft :
        ((List.range n1).map fun v => perms (neighbors (disjointUnionEdges n1 edges1 edges2) v)) =
        ((List.range n1).map fun v => perms (neighbors edges1 v)) := by
      apply list_map_congr
      intro v hv
      rw [neighbors_disjointUnion_left n1 edges1 edges2 v (List.mem_range.mp hv)]
    have hright :
        (((List.range n2).map (n1 + ·)).map fun v => perms (neighbors (disjointUnionEdges n1 edges1 edges2) v)) =
        ((List.range n2).map fun w => (perms (neighbors edges2 w)).map (List.map (· + n1))) := by
      rw [List.map_map]
      apply list_map_congr
      intro w _
      simp only [Function.comp_apply]
      have hcomm : n1 + w = w + n1 := Nat.add_comm n1 w
      rw [hcomm, neighbors_disjointUnion_right n1 edges1 edges2 hv1.2.1 w, perms_map]
    rw [hleft, hright]
    have hfold_map : ∀ (ls : List (List (List Nat))),
        (ls.map (List.map (List.map (· + n1)))).foldr
          (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]] =
        (ls.foldr (fun l acc => l.flatMap fun p => acc.map (p :: ·)) [[]]).map
          (List.map (List.map (· + n1))) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l rest ih =>
        simp only [List.map_cons, List.foldr_cons, ih, List.flatMap_map, List.map_flatMap]
        congr 1
        funext p
        rw [List.map_map, List.map_map]
        rfl
    have hrmap : ((List.range n2).map fun w => (perms (neighbors edges2 w)).map (List.map (· + n1))) =
        ((List.range n2).map fun w => perms (neighbors edges2 w)).map (List.map (List.map (· + n1))) := by
      rw [List.map_map]
      rfl
    rw [hrmap, hfold_map]
    congr 1
    funext ps1
    rw [List.map_map]
    rfl
  rw [halp, int_sum_flatMap, ← int_sum_map_mul_right]
  congr 1
  apply list_map_congr
  intro ps1 hps1
  have hlen1 : ps1.length = n1 := ((mem_allLocalPerms_iff n1 edges1 ps1).mp hps1).1
  rw [List.map_map, ← int_sum_map_mul_left]
  congr 1
  apply list_map_congr
  intro ps2 _
  simp only [Function.comp_apply, disjointUnionEdges, List.map_append, int_prod_append]
  congr 1
  · congr 1
    apply list_map_congr
    intro e he
    have he1 : e.1 < n1 := (hv1.2.1 e he).1
    have he2 : e.2 < n1 := (hv1.2.1 e he).2.1
    have hap1 : applyLocalPerm (disjointUnionEdges n1 edges1 edges2)
        (ps1 ++ ps2.map (List.map (· + n1))) e.1 e.2 = applyLocalPerm edges1 ps1 e.1 e.2 := by
      simp only [applyLocalPerm, neighbors_disjointUnion_left n1 edges1 edges2 e.1 he1]
      have hget : (ps1 ++ ps2.map (List.map (· + n1))).getD e.1 [] = ps1.getD e.1 [] := by
        simp [List.getD, List.getElem?_append_left (by omega : e.1 < ps1.length)]
      rw [hget]
    have hap2 : applyLocalPerm (disjointUnionEdges n1 edges1 edges2)
        (ps1 ++ ps2.map (List.map (· + n1))) e.2 e.1 = applyLocalPerm edges1 ps1 e.2 e.1 := by
      simp only [applyLocalPerm, neighbors_disjointUnion_left n1 edges1 edges2 e.2 he2]
      have hget : (ps1 ++ ps2.map (List.map (· + n1))).getD e.2 [] = ps1.getD e.2 [] := by
        simp [List.getD, List.getElem?_append_left (by omega : e.2 < ps1.length)]
      rw [hget]
    simp only [disjointUnionEdges] at hap1 hap2
    rw [hap1, hap2]
  · rw [List.map_map]
    congr 1
    apply list_map_congr
    intro e _
    simp only [Function.comp_apply]
    have hap1 : applyLocalPerm (disjointUnionEdges n1 edges1 edges2)
        (ps1 ++ ps2.map (List.map (· + n1))) (e.1 + n1) (e.2 + n1) =
        applyLocalPerm edges2 ps2 e.1 e.2 + n1 := by
      simp only [applyLocalPerm, neighbors_disjointUnion_right n1 edges1 edges2 hv1.2.1 e.1]
      have hget : (ps1 ++ ps2.map (List.map (· + n1))).getD (e.1 + n1) [] =
          (ps2.getD e.1 []).map (· + n1) := by
        have hge : ps1.length ≤ e.1 + n1 := by omega
        have hsub : e.1 + n1 - ps1.length = e.1 := by omega
        simp only [List.getD, List.getElem?_append_right hge, hsub, List.getElem?_map]
        cases ps2[e.1]? <;> rfl
      rw [hget, lookupAssoc_map_add]
    have hap2 : applyLocalPerm (disjointUnionEdges n1 edges1 edges2)
        (ps1 ++ ps2.map (List.map (· + n1))) (e.2 + n1) (e.1 + n1) =
        applyLocalPerm edges2 ps2 e.2 e.1 + n1 := by
      simp only [applyLocalPerm, neighbors_disjointUnion_right n1 edges1 edges2 hv1.2.1 e.2]
      have hget : (ps1 ++ ps2.map (List.map (· + n1))).getD (e.2 + n1) [] =
          (ps2.getD e.2 []).map (· + n1) := by
        have hge : ps1.length ≤ e.2 + n1 := by omega
        have hsub : e.2 + n1 - ps1.length = e.2 := by omega
        simp only [List.getD, List.getElem?_append_right hge, hsub, List.getElem?_map]
        cases ps2[e.2]? <;> rfl
      rw [hget, lookupAssoc_map_add]
    simp only [disjointUnionEdges] at hap1 hap2
    rw [hap1, hap2]

/-! ### Section 6: Part 5 — Complete Graph `K_n` Alternating & Vandermonde Vanishing -/

private theorem mem_completeEdges_iff (n : Nat) (e : Nat × Nat) :
    e ∈ completeEdges n ↔ e.1 < e.2 ∧ e.2 < n := by
  simp only [completeEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
             List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
    exact ⟨hij, hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, by omega, e.2, ⟨h2, h1⟩, by cases e; rfl⟩

private theorem part5_complete_valid (n : Nat) : isValidGraph n (completeEdges n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [completeEdges]
    refine nodup_flatMap_of List.nodup_range ?_ ?_
    · intro i _
      apply nodup_map_of_inj_on (List.nodup_range.filter _)
      intro a _ b _ hab
      exact (Prod.mk.inj hab).2
    · intro i1 _ i2 _ hne e he1 he2
      rcases List.mem_map.mp he1 with ⟨j1, _, rfl⟩
      rcases List.mem_map.mp he2 with ⟨j2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  · intro e he
    rcases (mem_completeEdges_iff n e).mp he with ⟨h1, h2⟩
    exact ⟨by omega, h2, by omega⟩
  · intro e he hmem
    rcases (mem_completeEdges_iff n e).mp he with ⟨h1, _⟩
    rcases (mem_completeEdges_iff n (e.2, e.1)).mp hmem with ⟨h2, _⟩
    omega

private theorem swapVert_invol (u v k : Nat) : swapVert u v (swapVert u v k) = k := by
  simp only [swapVert]
  by_cases hku : k = u
  · rw [hku]
    by_cases huv : v = u
    · rw [huv]; simp
    · simp [beq_false_of_ne huv]
  · by_cases hkv : k = v
    · rw [hkv]; simp [beq_false_of_ne (fun h => hku (hkv.trans h))]
    · simp [beq_false_of_ne hku, beq_false_of_ne hkv]

private theorem swapVert_lt (n u v k : Nat) (hu : u < n) (hv : v < n) (hk : k < n) :
    swapVert u v k < n := by
  simp only [swapVert]
  by_cases hku : k = u
  · subst hku; simp [hv]
  · by_cases hkv : k = v
    · subst hkv; simp [beq_false_of_ne hku, hu]
    · simp [beq_false_of_ne hku, beq_false_of_ne hkv, hk]

private theorem swapVert_isGraphAuto (n u v : Nat) (hu : u < n) (hv : v < n) :
    isGraphAuto n (completeEdges n) (swapVert u v) (swapVert u v) := by
  refine ⟨fun k hk => ⟨swapVert_lt n u v k hu hv hk, swapVert_lt n u v k hu hv hk,
                       swapVert_invol u v k, swapVert_invol u v k⟩, ?_⟩
  intro i j hi hj
  rw [mem_completeEdges_iff, mem_completeEdges_iff, mem_completeEdges_iff, mem_completeEdges_iff]
  have hsi : swapVert u v i < n := swapVert_lt n u v i hu hv hi
  have hsj : swapVert u v j < n := swapVert_lt n u v j hu hv hj
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · have hne : swapVert u v i ≠ swapVert u v j := by
        intro heq
        have := congrArg (swapVert u v) heq
        rw [swapVert_invol, swapVert_invol] at this
        omega
      by_cases hlt : swapVert u v i < swapVert u v j
      · exact Or.inl ⟨hlt, hsj⟩
      · exact Or.inr ⟨by omega, hsi⟩
    · have hne : swapVert u v i ≠ swapVert u v j := by
        intro heq
        have := congrArg (swapVert u v) heq
        rw [swapVert_invol, swapVert_invol] at this
        omega
      by_cases hlt : swapVert u v i < swapVert u v j
      · exact Or.inl ⟨hlt, hsj⟩
      · exact Or.inr ⟨by omega, hsi⟩
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · have hne : i ≠ j := by intro heq; subst heq; omega
      by_cases hlt : i < j
      · exact Or.inl ⟨hlt, hj⟩
      · exact Or.inr ⟨by omega, hi⟩
    · have hne : i ≠ j := by intro heq; subst heq; omega
      by_cases hlt : i < j
      · exact Or.inl ⟨hlt, hj⟩
      · exact Or.inr ⟨by omega, hi⟩

private theorem reversedEdgesCount_complete_swap (n u v : Nat) (huv : u < v) (hvn : v < n) :
    reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v - u - 1) + 1 := by
  simp only [reversedEdgesCount]
  let p : Nat × Nat → Bool := fun e => (completeEdges n).contains (swapVert u v e.2, swapVert u v e.1)
  have hp_iff : ∀ e ∈ completeEdges n,
      p e = true ↔ (e = (u, v) ∨ (e.1 = u ∧ u < e.2 ∧ e.2 < v) ∨ (u < e.1 ∧ e.1 < v ∧ e.2 = v)) := by
    intro e he
    rcases (mem_completeEdges_iff n e).mp he with ⟨h12, h2n⟩
    simp only [p, List.contains_iff_mem, mem_completeEdges_iff]
    have hs1 : swapVert u v e.1 < n := swapVert_lt n u v e.1 (by omega) hvn (by omega)
    have hs2 : swapVert u v e.2 < n := swapVert_lt n u v e.2 (by omega) hvn h2n
    simp only [hs1, and_true]
    rcases e with ⟨a, b⟩
    simp only at h12 h2n hs1 hs2 ⊢
    simp only [swapVert]
    by_cases ha_u : a = u
    · rw [ha_u] at h12 ⊢
      by_cases hb_v : b = v
      · rw [hb_v]; simp [beq_false_of_ne (by omega : v ≠ u), huv]
      · have hbu : b ≠ u := by omega
        simp [beq_false_of_ne hbu, beq_false_of_ne hb_v]
        omega
    · by_cases ha_v : a = v
      · rw [ha_v] at h12 ⊢
        have hbu : b ≠ u := by omega
        have hbv : b ≠ v := by omega
        simp [beq_false_of_ne (by omega : v ≠ u), beq_false_of_ne hbu, beq_false_of_ne hbv]
        omega
      · by_cases hb_u : b = u
        · rw [hb_u] at h12 h2n ⊢
          simp [beq_false_of_ne ha_u, beq_false_of_ne ha_v]
          omega
        · by_cases hb_v : b = v
          · rw [hb_v] at h12 h2n ⊢
            simp [beq_false_of_ne ha_u, beq_false_of_ne ha_v, beq_false_of_ne (by omega : v ≠ u)]
            omega
          · simp [beq_false_of_ne ha_u, beq_false_of_ne ha_v, beq_false_of_ne hb_u, beq_false_of_ne hb_v]
            omega
  let target : List (Nat × Nat) :=
    (u, v) ::
      ((List.range' (u + 1) (v - u - 1)).map (fun b => (u, b))) ++
      ((List.range' (u + 1) (v - u - 1)).map (fun a => (a, v)))
  have hnd_filt : ((completeEdges n).filter p).Nodup :=
    (part5_complete_valid n).1.filter p
  have hnd_target : target.Nodup := by
    simp only [target]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
        have hb_lt := (List.mem_range'_1.mp hb).2
        have hbv : b = v := (Prod.mk.inj heq).2
        omega
      · apply nodup_map_of_inj_on List.nodup_range'
        intro a _ b _ hab; exact (Prod.mk.inj hab).2
    · apply nodup_map_of_inj_on List.nodup_range'
      intro a _ b _ hab; exact (Prod.mk.inj hab).1
    · intro e1 he1 e2 he2 heq
      subst heq
      simp only [List.mem_cons, List.mem_map] at he1 he2
      rcases he2 with ⟨a, ha, h_eq⟩
      have ha_gt := (List.mem_range'_1.mp ha).1
      rcases he1 with h1 | ⟨b, _, h2⟩
      · rw [h1] at h_eq
        have hau : a = u := (Prod.mk.inj h_eq).1
        omega
      · rw [← h2] at h_eq
        have hau : a = u := (Prod.mk.inj h_eq).1
        omega
  have hperm : ((completeEdges n).filter p).Perm target := by
    refine (List.perm_ext_iff_of_nodup hnd_filt hnd_target).mpr ?_
    intro e
    simp only [List.mem_filter, target, List.mem_append, List.mem_cons, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨he, hpe⟩
      rcases (hp_iff e he).mp hpe with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; left; rfl
      · left; right
        refine ⟨e.2, ⟨by omega, by omega⟩, by cases e; simp only at h1; rw [h1]⟩
      · right
        refine ⟨e.1, ⟨by omega, by omega⟩, by cases e; simp only at h3; rw [h3]⟩
    · rintro ((rfl | ⟨b, ⟨hb1, hb2⟩, rfl⟩) | ⟨a, ⟨ha1, ha2⟩, rfl⟩)
      · have hm : (u, v) ∈ completeEdges n := (mem_completeEdges_iff n (u, v)).mpr ⟨huv, hvn⟩
        exact ⟨hm, (hp_iff _ hm).mpr (Or.inl rfl)⟩
      · have hm : (u, b) ∈ completeEdges n := (mem_completeEdges_iff n (u, b)).mpr ⟨by omega, by omega⟩
        exact ⟨hm, (hp_iff _ hm).mpr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))⟩
      · have hm : (a, v) ∈ completeEdges n := (mem_completeEdges_iff n (a, v)).mpr ⟨by omega, hvn⟩
        exact ⟨hm, (hp_iff _ hm).mpr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))⟩
  rw [hperm.length_eq]
  simp only [target, List.length_append, List.length_cons, List.length_map, List.length_range']
  omega

private theorem part5_complete_alt (n u v : Nat) (huv : u < v) (hvn : v < n) (x : Nat → Int) :
    reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v - u - 1) + 1 ∧
    spinorIG n (completeEdges n) (fun k => x (swapVert u v k)) =
      - spinorIG n (completeEdges n) x ∧
    (x u = x v → spinorIG n (completeEdges n) x = 0) := by
  have hrev := reversedEdgesCount_complete_swap n u v huv hvn
  have hauto := swapVert_isGraphAuto n u v (by omega) hvn
  have hcov := part3_graph_auto n (completeEdges n) (part5_complete_valid n)
    (swapVert u v) (swapVert u v) hauto (fun _ => 1) x
  have hpow : (-1 : Int) ^ (2 * (v - u - 1) + 1) = -1 := by
    have hodd : ∀ m : Nat, (-1 : Int) ^ (2 * m + 1) = -1 := by
      intro m
      induction m with
      | zero => decide
      | succ k ih =>
        have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [heq, Int.pow_succ, Int.pow_succ, ih]
        decide
    exact hodd (v - u - 1)
  have halt : spinorIG n (completeEdges n) (fun k => x (swapVert u v k)) =
      - spinorIG n (completeEdges n) x := by
    simp only [spinorIG]
    rw [hcov, hrev, hpow, Int.neg_mul, Int.one_mul]
  refine ⟨hrev, halt, ?_⟩
  intro hxuv
  have hfun : (fun k => x (swapVert u v k)) = x := by
    funext k
    simp only [swapVert]
    by_cases hku : k = u
    · subst hku; simp [hxuv]
    · by_cases hkv : k = v
      · subst hkv; simp [beq_false_of_ne hku, hxuv]
      · simp [beq_false_of_ne hku, beq_false_of_ne hkv]
  rw [hfun] at halt
  omega

/-! ### Section 7: Part 6 — Exact Polynomial Reflection (`Poly4`) for All Four Examples -/

private abbrev Mono4 := Nat × Nat × Nat × Nat
private abbrev Poly4 := List (Mono4 × Int)

private def monoCmp (a b : Mono4) : Ordering :=
  match compare a.1 b.1 with
  | .eq =>
    match compare a.2.1 b.2.1 with
    | .eq =>
      match compare a.2.2.1 b.2.2.1 with
      | .eq => compare a.2.2.2 b.2.2.2
      | o => o
    | o => o
  | o => o

private def monoEval (m : Mono4) (x0 x1 x2 x3 : Int) : Int :=
  x0 ^ m.1 * (x1 ^ m.2.1 * (x2 ^ m.2.2.1 * x3 ^ m.2.2.2))

private def monoMul (a b : Mono4) : Mono4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private theorem monoEval_mul (a b : Mono4) (x0 x1 x2 x3 : Int) :
    monoEval (monoMul a b) x0 x1 x2 x3 =
      monoEval a x0 x1 x2 x3 * monoEval b x0 x1 x2 x3 := by
  simp only [monoEval, monoMul, Int.pow_add]
  have h2 : x2 ^ a.2.2.1 * x2 ^ b.2.2.1 * (x3 ^ a.2.2.2 * x3 ^ b.2.2.2) =
      x2 ^ a.2.2.1 * x3 ^ a.2.2.2 * (x2 ^ b.2.2.1 * x3 ^ b.2.2.2) := by
    rw [Int.mul_assoc, Int.mul_left_comm (x2 ^ b.2.2.1) (x3 ^ a.2.2.2), ← Int.mul_assoc]
  have h1 : x1 ^ a.2.1 * x1 ^ b.2.1 * (x2 ^ a.2.2.1 * x3 ^ a.2.2.2 * (x2 ^ b.2.2.1 * x3 ^ b.2.2.2)) =
      x1 ^ a.2.1 * (x2 ^ a.2.2.1 * x3 ^ a.2.2.2) * (x1 ^ b.2.1 * (x2 ^ b.2.2.1 * x3 ^ b.2.2.2)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (x1 ^ b.2.1) (x2 ^ a.2.2.1 * x3 ^ a.2.2.2), ← Int.mul_assoc]
  have h0 : x0 ^ a.1 * x0 ^ b.1 *
      (x1 ^ a.2.1 * (x2 ^ a.2.2.1 * x3 ^ a.2.2.2) * (x1 ^ b.2.1 * (x2 ^ b.2.2.1 * x3 ^ b.2.2.2))) =
      x0 ^ a.1 * (x1 ^ a.2.1 * (x2 ^ a.2.2.1 * x3 ^ a.2.2.2)) *
      (x0 ^ b.1 * (x1 ^ b.2.1 * (x2 ^ b.2.2.1 * x3 ^ b.2.2.2))) := by
    rw [Int.mul_assoc, Int.mul_left_comm (x0 ^ b.1) (x1 ^ a.2.1 * (x2 ^ a.2.2.1 * x3 ^ a.2.2.2)), ← Int.mul_assoc]
  rw [h2, h1, h0]

private theorem monoCmp_eq_iff (a b : Mono4) : monoCmp a b = .eq → a = b := by
  intro h
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [monoCmp] at h
  cases hc0 : compare a0 b0 <;> rw [hc0] at h
  · cases h
  · have e0 : a0 = b0 := Nat.compare_eq_eq.mp hc0
    cases hc1 : compare a1 b1 <;> rw [hc1] at h
    · cases h
    · have e1 : a1 = b1 := Nat.compare_eq_eq.mp hc1
      cases hc2 : compare a2 b2 <;> rw [hc2] at h
      · cases h
      · have e2 : a2 = b2 := Nat.compare_eq_eq.mp hc2
        have e3 : a3 = b3 := Nat.compare_eq_eq.mp h
        subst e0 e1 e2 e3; rfl
      · cases h
    · cases h
  · cases h

private def poly4Eval (p : Poly4) (x0 x1 x2 x3 : Int) : Int :=
  (p.map fun t => t.2 * monoEval t.1 x0 x1 x2 x3).sum

private def poly4InsertTerm (m : Mono4) (c : Int) : Poly4 → Poly4
  | [] => if c == 0 then [] else [(m, c)]
  | (m2, c2) :: q1 =>
    match monoCmp m m2 with
    | .lt => if c == 0 then (m2, c2) :: q1 else (m, c) :: (m2, c2) :: q1
    | .gt => (m2, c2) :: poly4InsertTerm m c q1
    | .eq =>
      let c' := c + c2
      if c' == 0 then q1 else (m2, c') :: q1

private theorem poly4Eval_insertTerm (m : Mono4) (c : Int) (q : Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4InsertTerm m c q) x0 x1 x2 x3 =
      c * monoEval m x0 x1 x2 x3 + poly4Eval q x0 x1 x2 x3 := by
  induction q with
  | nil =>
    simp only [poly4InsertTerm, poly4Eval, List.map_nil, List.sum_nil, Int.add_zero]
    by_cases hc : c = 0
    · subst hc; simp
    · simp [beq_false_of_ne hc]
  | cons t q1 ih =>
    rcases t with ⟨m2, c2⟩
    simp only [poly4InsertTerm]
    cases hcmp : monoCmp m m2 with
    | lt =>
      by_cases hc : c = 0
      · subst hc; simp [poly4Eval]
      · simp [beq_false_of_ne hc, poly4Eval]
    | gt =>
      simp only [poly4Eval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; omega
    | eq =>
      have hm : m = m2 := monoCmp_eq_iff m m2 hcmp
      subst hm
      simp only [poly4Eval, List.map_cons, List.sum_cons]
      by_cases hc : c + c2 = 0
      · have hcb : (c + c2 == 0) = true := beq_iff_eq.mpr hc
        simp only [hcb, ↓reduceIte]
        have hzero : c * monoEval m x0 x1 x2 x3 + c2 * monoEval m x0 x1 x2 x3 = 0 := by
          rw [← Int.add_mul, hc, Int.zero_mul]
        omega
      · have hcb : (c + c2 == 0) = false := beq_false_of_ne hc
        simp only [hcb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Int.add_mul]
        omega

private def poly4Add (p q : Poly4) : Poly4 :=
  p.foldr (fun t acc => poly4InsertTerm t.1 t.2 acc) q

private theorem poly4Eval_add (p q : Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Add p q) x0 x1 x2 x3 =
      poly4Eval p x0 x1 x2 x3 + poly4Eval q x0 x1 x2 x3 := by
  induction p with
  | nil => simp [poly4Add, poly4Eval]
  | cons t p1 ih =>
    simp only [poly4Add, List.foldr_cons] at ih ⊢
    rw [poly4Eval_insertTerm, ih]
    simp only [poly4Eval, List.map_cons, List.sum_cons]
    omega

private def poly4Neg (p : Poly4) : Poly4 :=
  p.map fun t => (t.1, -t.2)

private theorem poly4Eval_neg (p : Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Neg p) x0 x1 x2 x3 = - poly4Eval p x0 x1 x2 x3 := by
  induction p with
  | nil => simp [poly4Neg, poly4Eval]
  | cons t rest ih =>
    simp only [poly4Neg, poly4Eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.neg_mul, Int.neg_add]

private def poly4Sub (p q : Poly4) : Poly4 := poly4Add p (poly4Neg q)

private theorem poly4Eval_sub (p q : Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Sub p q) x0 x1 x2 x3 =
      poly4Eval p x0 x1 x2 x3 - poly4Eval q x0 x1 x2 x3 := by
  rw [poly4Sub, poly4Eval_add, poly4Eval_neg, Int.sub_eq_add_neg]

private def poly4MulTerm (m : Mono4) (c : Int) (p : Poly4) : Poly4 :=
  if c == 0 then []
  else p.foldr (fun t acc => poly4Add [(monoMul m t.1, c * t.2)] acc) []

private theorem poly4Eval_mulTerm (m : Mono4) (c : Int) (p : Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4MulTerm m c p) x0 x1 x2 x3 =
      c * monoEval m x0 x1 x2 x3 * poly4Eval p x0 x1 x2 x3 := by
  simp only [poly4MulTerm]
  by_cases hc : c = 0
  · subst hc; simp [poly4Eval]
  · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [poly4Eval]
    | cons t rest ih =>
      simp only [List.foldr_cons, poly4Eval_add, ih]
      simp only [poly4Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      rw [monoEval_mul, Int.mul_add]
      congr 1
      rw [Int.mul_assoc, Int.mul_left_comm t.2 (monoEval m x0 x1 x2 x3), ← Int.mul_assoc]

private def poly4Mul (p q : Poly4) : Poly4 :=
  p.foldr (fun t acc => poly4Add (poly4MulTerm t.1 t.2 q) acc) []

private theorem poly4Eval_mul (p q : Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Mul p q) x0 x1 x2 x3 =
      poly4Eval p x0 x1 x2 x3 * poly4Eval q x0 x1 x2 x3 := by
  induction p with
  | nil => simp [poly4Mul, poly4Eval]
  | cons t rest ih =>
    simp only [poly4Mul, List.foldr_cons, poly4Eval_add, poly4Eval_mulTerm] at ih ⊢
    rw [ih]
    simp only [poly4Eval, List.map_cons, List.sum_cons, Int.add_mul]

private def poly4Const (c : Int) : Poly4 :=
  if c == 0 then [] else [((0, 0, 0, 0), c)]

private theorem poly4Eval_const (c x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Const c) x0 x1 x2 x3 = c := by
  simp only [poly4Const]
  by_cases hc : c = 0
  · subst hc; simp [poly4Eval]
  · simp [beq_false_of_ne hc, poly4Eval, monoEval]

private def poly4Var (k : Nat) : Poly4 :=
  match k with
  | 0 => [((1, 0, 0, 0), 1)]
  | 1 => [((0, 1, 0, 0), 1)]
  | 2 => [((0, 0, 1, 0), 1)]
  | 3 => [((0, 0, 0, 1), 1)]
  | _ => []

private theorem poly4Eval_var (k : Nat) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Var k) x0 x1 x2 x3 = vec4 x0 x1 x2 x3 k := by
  match k with
  | 0 => simp [poly4Var, poly4Eval, monoEval, vec4, Int.pow_one]
  | 1 => simp [poly4Var, poly4Eval, monoEval, vec4, Int.pow_one]
  | 2 => simp [poly4Var, poly4Eval, monoEval, vec4, Int.pow_one]
  | 3 => simp [poly4Var, poly4Eval, monoEval, vec4, Int.pow_one]
  | k + 4 => simp [poly4Var, poly4Eval, vec4]

private def poly4Sum (ps : List Poly4) : Poly4 :=
  ps.foldr poly4Add []

private theorem poly4Eval_sum (ps : List Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Sum ps) x0 x1 x2 x3 =
      (ps.map fun p => poly4Eval p x0 x1 x2 x3).sum := by
  induction ps with
  | nil => simp [poly4Sum, poly4Eval]
  | cons p rest ih =>
    simp only [poly4Sum, List.foldr_cons, poly4Eval_add, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private def poly4Prod (ps : List Poly4) : Poly4 :=
  ps.foldr poly4Mul (poly4Const 1)

private theorem poly4Eval_prod (ps : List Poly4) (x0 x1 x2 x3 : Int) :
    poly4Eval (poly4Prod ps) x0 x1 x2 x3 =
      (ps.map fun p => poly4Eval p x0 x1 x2 x3).prod := by
  induction ps with
  | nil => simp [poly4Prod, poly4Eval_const]
  | cons p rest ih =>
    simp only [poly4Prod, List.foldr_cons, poly4Eval_mul, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]

private def nonzeroEdgeAssignments : List (Nat × Nat) → List (Nat → Nat → Bool)
  | [] => [fun _ _ => false]
  | (i, j) :: rest =>
    (nonzeroEdgeAssignments rest).flatMap fun A =>
      [(false, true), (true, false)].map fun ab =>
        fun u v =>
          if u == i && v == j then ab.1
          else if u == j && v == i then ab.2
          else A u v

private theorem spinorIG_eq_nonzero_clean (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (x : Nat → Int) :
    spinorIG n edges x =
      ((nonzeroEdgeAssignments edges).map fun A =>
        omegaProd edges A * fullTensorHom n edges (fun _ => 1) x A).sum := by
  simp only [spinorIG, spinorIGHom]
  rcases hv with ⟨hnd, hrng, hno_opp⟩
  have hgen : ∀ (es : List (Nat × Nat)),
      es.Nodup → (∀ e ∈ es, e.1 ≠ e.2) → (∀ e ∈ es, (e.2, e.1) ∉ es) →
      ∀ (F : (Nat → Nat → Bool) → Int),
      ((allEdgeAssignments es).map fun A => omegaProd es A * F A).sum =
      ((nonzeroEdgeAssignments es).map fun A => omegaProd es A * F A).sum := by
    intro es
    induction es with
    | nil => intro _ _ _ F; rfl
    | cons e rest ih =>
      intro hnd_e hnl_e hno_e F
      rw [List.nodup_cons] at hnd_e
      rcases hnd_e with ⟨he_not_in, hnd_rest⟩
      have hnl_rest : ∀ e' ∈ rest, e'.1 ≠ e'.2 := fun e' he' => hnl_e e' (List.mem_cons_of_mem _ he')
      have hno_rest : ∀ e' ∈ rest, (e'.2, e'.1) ∉ rest :=
        fun e' he' hm => hno_e e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hm)
      have he_opp_not_in : (e.2, e.1) ∉ rest :=
        fun hm => hno_e e (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm)
      rcases e with ⟨i, j⟩
      have hne : i ≠ j := hnl_e (i, j) (List.mem_cons_self ..)
      have hji : (j == i && i == j) = false := by simp [beq_false_of_ne hne.symm]
      have homega_rest : ∀ (A : Nat → Nat → Bool) (a b : Bool),
          omegaProd rest (fun u v => if u == i && v == j then a else if u == j && v == i then b else A u v) =
          omegaProd rest A := by
        intro A a b
        simp only [omegaProd]
        congr 1
        apply list_map_congr
        intro e' he'
        rcases e' with ⟨u, v⟩
        have h1 : ¬ (u = i ∧ v = j) := fun ⟨hu, hv⟩ => he_not_in (hu ▸ hv ▸ he')
        have h2 : ¬ (u = j ∧ v = i) := fun ⟨hu, hv⟩ => he_opp_not_in (hu ▸ hv ▸ he')
        have hb1 : (u == i && v == j) = false := by
          by_cases hu : u = i
          · subst hu; simp [beq_false_of_ne (fun hv => h1 ⟨rfl, hv⟩)]
          · simp [beq_false_of_ne hu]
        have hb2 : (u == j && v == i) = false := by
          by_cases hu : u = j
          · subst hu; simp [beq_false_of_ne (fun hv => h2 ⟨rfl, hv⟩)]
          · simp [beq_false_of_ne hu]
        have hb3 : (v == i && u == j) = false := by
          by_cases hv : v = i
          · subst hv; simp [beq_false_of_ne (fun hu => h2 ⟨hu, rfl⟩)]
          · simp [beq_false_of_ne hv]
        have hb4 : (v == j && u == i) = false := by
          by_cases hv : v = j
          · subst hv; simp [beq_false_of_ne (fun hu => h1 ⟨hu, rfl⟩)]
          · simp [beq_false_of_ne hv]
        simp [hb1, hb2, hb3, hb4]
      let G : (Nat → Nat → Bool) → Int := fun A =>
        F (fun u v => if u == i && v == j then false else if u == j && v == i then true else A u v) -
        F (fun u v => if u == i && v == j then true else if u == j && v == i then false else A u v)
      have hred_all : ∀ A : Nat → Nat → Bool,
          (([(false, false), (false, true), (true, false), (true, true)].map fun ab =>
            fun u v => if u == i && v == j then ab.1 else if u == j && v == i then ab.2 else A u v).map
            fun A' => omegaProd ((i, j) :: rest) A' * F A').sum =
          omegaProd rest A * G A := by
        intro A
        have h1 := homega_rest A false true
        have h2 := homega_rest A true false
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                   omegaProd, List.prod_cons, beq_self_eq_true, Bool.and_self,
                   ↓reduceIte, hji, Bool.false_eq_true] at h1 h2 ⊢
        rw [h1, h2]
        simp only [omegaForm, Int.zero_mul, Int.zero_add, Int.add_zero,
                   Int.one_mul, Int.neg_mul, G, Int.mul_sub]
        omega
      have hred_nz : ∀ A : Nat → Nat → Bool,
          (([(false, true), (true, false)].map fun ab =>
            fun u v => if u == i && v == j then ab.1 else if u == j && v == i then ab.2 else A u v).map
            fun A' => omegaProd ((i, j) :: rest) A' * F A').sum =
          omegaProd rest A * G A := by
        intro A
        have h1 := homega_rest A false true
        have h2 := homega_rest A true false
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                   omegaProd, List.prod_cons, beq_self_eq_true, Bool.and_self,
                   ↓reduceIte, hji, Bool.false_eq_true] at h1 h2 ⊢
        rw [h1, h2]
        simp only [omegaForm, Int.add_zero, Int.one_mul, Int.neg_mul, G, Int.mul_sub]
        omega
      simp only [allEdgeAssignments, nonzeroEdgeAssignments, int_sum_flatMap]
      rw [list_map_congr (fun A _ => hred_all A), list_map_congr (fun A _ => hred_nz A)]
      exact ih hnd_rest hnl_rest hno_rest G
  exact hgen edges hnd (fun e he => (hrng e he).2.2) hno_opp (fullTensorHom n edges (fun _ => 1) x)

private def spinorPoly4 (j : Nat) (idx : Bool) : Poly4 :=
  if idx then poly4Var j else poly4Const 1

private theorem poly4Eval_spinorPoly4 (j : Nat) (idx : Bool) (x0 x1 x2 x3 : Int) :
    poly4Eval (spinorPoly4 j idx) x0 x1 x2 x3 = spinorHom (fun _ => 1) (vec4 x0 x1 x2 x3) j idx := by
  cases idx with
  | false => simp [spinorPoly4, spinorHom, poly4Eval_const]
  | true => simp [spinorPoly4, spinorHom, poly4Eval_var]

private def vertexTensorPoly4 (edges : List (Nat × Nat)) (A : Nat → Nat → Bool) (v : Nat) : Poly4 :=
  let nbrs := neighbors edges v
  poly4Sum ((perms nbrs).map fun p =>
    poly4Prod ((nbrs.zip p).map fun jp => spinorPoly4 jp.2 (A v jp.1)))

private theorem poly4Eval_vertexTensorPoly4 (edges : List (Nat × Nat)) (A : Nat → Nat → Bool)
    (v : Nat) (x0 x1 x2 x3 : Int) :
    poly4Eval (vertexTensorPoly4 edges A v) x0 x1 x2 x3 =
      vertexTensorHom edges (fun _ => 1) (vec4 x0 x1 x2 x3) A v := by
  simp only [vertexTensorPoly4, vertexTensorHom, poly4Eval_sum, List.map_map]
  congr 1
  apply list_map_congr
  intro p _
  simp only [Function.comp_apply, poly4Eval_prod, List.map_map]
  congr 1
  apply list_map_congr
  intro jp _
  exact poly4Eval_spinorPoly4 jp.2 (A v jp.1) x0 x1 x2 x3

private def fullTensorPoly4 (n : Nat) (edges : List (Nat × Nat)) (A : Nat → Nat → Bool) : Poly4 :=
  poly4Prod ((List.range n).map (vertexTensorPoly4 edges A))

private theorem poly4Eval_fullTensorPoly4 (n : Nat) (edges : List (Nat × Nat))
    (A : Nat → Nat → Bool) (x0 x1 x2 x3 : Int) :
    poly4Eval (fullTensorPoly4 n edges A) x0 x1 x2 x3 =
      fullTensorHom n edges (fun _ => 1) (vec4 x0 x1 x2 x3) A := by
  simp only [fullTensorPoly4, fullTensorHom, poly4Eval_prod, List.map_map]
  congr 1
  apply list_map_congr
  intro v _
  exact poly4Eval_vertexTensorPoly4 edges A v x0 x1 x2 x3

private def spinorIGPoly4 (n : Nat) (edges : List (Nat × Nat)) : Poly4 :=
  poly4Sum ((nonzeroEdgeAssignments edges).map fun A =>
    poly4Mul (poly4Const (omegaProd edges A)) (fullTensorPoly4 n edges A))

private theorem poly4Eval_spinorIGPoly4 (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (x0 x1 x2 x3 : Int) :
    poly4Eval (spinorIGPoly4 n edges) x0 x1 x2 x3 = spinorIG n edges (vec4 x0 x1 x2 x3) := by
  rw [spinorIG_eq_nonzero_clean n edges hv]
  simp only [spinorIGPoly4, poly4Eval_sum, List.map_map]
  congr 1
  apply list_map_congr
  intro A _
  simp only [Function.comp_apply, poly4Eval_mul, poly4Eval_const, poly4Eval_fullTensorPoly4]

private theorem spinorIG_congr_lt (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (x1 x2 : Nat → Int) (h : ∀ v, v < n → x1 v = x2 v) :
    spinorIG n edges x1 = spinorIG n edges x2 := by
  rw [spinorIG, part1_spinor_eq_perm n edges hv, spinorIG, part1_spinor_eq_perm n edges hv]
  simp only [permIGHom]
  congr 1
  apply list_map_congr
  intro ps hps
  have hps_spec := (mem_allLocalPerms_iff n edges ps).mp hps
  have hnl : ∀ e ∈ edges, e.1 ≠ e.2 := fun e he => (hv.2.1 e he).2.2
  have hap_lt : ∀ v u, v < n → u ∈ neighbors edges v → applyLocalPerm edges ps v u < n := by
    intro v u hvn hu
    have hperm := hps_spec.2 v hvn
    have hmap := map_lookupAssoc_zip (neighbors edges v) (ps.getD v [])
      (neighbors_nodup n edges hv v) hperm.length_eq.symm
    have hm1 : applyLocalPerm edges ps v u ∈ ps.getD v [] := by
      rw [← hmap]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
    have hm2 : applyLocalPerm edges ps v u ∈ neighbors edges v := hperm.mem_iff.mp hm1
    rcases (mem_neighbors_iff edges v _ hnl).mp hm2 with he | he
    · exact (hv.2.1 (v, _) he).2.1
    · exact (hv.2.1 (_, v) he).1
  congr 1
  apply list_map_congr
  intro e he
  have hi : e.1 < n := (hv.2.1 e he).1
  have hj : e.2 < n := (hv.2.1 e he).2.1
  have h1 : applyLocalPerm edges ps e.1 e.2 < n :=
    hap_lt e.1 e.2 hi ((mem_neighbors_iff edges e.1 e.2 hnl).mpr (Or.inl he))
  have h2 : applyLocalPerm edges ps e.2 e.1 < n :=
    hap_lt e.2 e.1 hj ((mem_neighbors_iff edges e.2 e.1 hnl).mpr (Or.inr he))
  rw [h _ h1, h _ h2]

private def pX0 : Poly4 := poly4Var 0
private def pX1 : Poly4 := poly4Var 1
private def pX2 : Poly4 := poly4Var 2
private def pX3 : Poly4 := poly4Var 3

private def expectedK3 : Poly4 :=
  poly4Mul (poly4Const 4)
    (poly4Mul (poly4Sub pX0 pX1)
      (poly4Mul (poly4Sub pX0 pX2) (poly4Sub pX1 pX2)))

private def expectedP3 : Poly4 :=
  poly4Mul (poly4Const 2)
    (poly4Mul (poly4Sub pX0 pX1) (poly4Sub pX0 pX2))

private def expectedK4 : Poly4 :=
  poly4Mul (poly4Const 144)
    (poly4Mul (poly4Sub pX0 pX1)
      (poly4Mul (poly4Sub pX0 pX2)
        (poly4Mul (poly4Sub pX0 pX3)
          (poly4Mul (poly4Sub pX1 pX2)
            (poly4Mul (poly4Sub pX1 pX3) (poly4Sub pX2 pX3))))))

private def expectedK22 : Poly4 :=
  poly4Add
    (poly4Sub
      (poly4Sub
        (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX0 pX0) (poly4Mul pX1 pX1)))
        (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX0 pX0) (poly4Mul pX1 pX2))))
      (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX0 pX0) (poly4Mul pX1 pX3))))
    (poly4Add
      (poly4Add
        (poly4Add
          (poly4Mul (poly4Const 2) (poly4Mul (poly4Mul pX0 pX0) (poly4Mul pX2 pX2)))
          (poly4Mul (poly4Const 12) (poly4Mul (poly4Mul pX0 pX0) (poly4Mul pX2 pX3))))
        (poly4Mul (poly4Const 2) (poly4Mul (poly4Mul pX0 pX0) (poly4Mul pX3 pX3))))
      (poly4Add
        (poly4Sub
          (poly4Sub
            (poly4Add
              (poly4Add
                (poly4Mul (poly4Const 12) (poly4Mul (poly4Mul pX0 pX1) (poly4Mul pX2 pX2)))
                (poly4Mul (poly4Const 40) (poly4Mul (poly4Mul pX0 pX1) (poly4Mul pX2 pX3))))
              (poly4Mul (poly4Const 12) (poly4Mul (poly4Mul pX0 pX1) (poly4Mul pX3 pX3))))
            (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX0 pX1) (poly4Mul pX1 pX2))))
          (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX0 pX1) (poly4Mul pX1 pX3))))
        (poly4Add
          (poly4Sub
            (poly4Sub
              (poly4Add
                (poly4Add
                  (poly4Mul (poly4Const 2) (poly4Mul (poly4Mul pX1 pX1) (poly4Mul pX2 pX2)))
                  (poly4Mul (poly4Const 12) (poly4Mul (poly4Mul pX1 pX1) (poly4Mul pX2 pX3))))
                (poly4Mul (poly4Const 2) (poly4Mul (poly4Mul pX1 pX1) (poly4Mul pX3 pX3))))
              (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX0 pX2) (poly4Mul pX2 pX3))))
            (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX0 pX2) (poly4Mul pX3 pX3))))
          (poly4Sub
            (poly4Sub
              (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX2 pX2) (poly4Mul pX3 pX3)))
              (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX1 pX2) (poly4Mul pX2 pX3))))
            (poly4Mul (poly4Const 16) (poly4Mul (poly4Mul pX1 pX2) (poly4Mul pX3 pX3)))))))

private theorem k3_poly4_eq : spinorIGPoly4 3 (completeEdges 3) = expectedK3 := by decide +kernel
private theorem p3_poly4_eq : spinorIGPoly4 3 [(0, 1), (0, 2)] = expectedP3 := by decide +kernel
private theorem k4_poly4_eq : spinorIGPoly4 4 (completeEdges 4) = expectedK4 := by decide +kernel
private theorem k22_poly4_eq : spinorIGPoly4 4 [(0, 2), (0, 3), (1, 2), (1, 3)] = expectedK22 := by decide +kernel

private theorem p3_valid : isValidGraph 3 [(0, 1), (0, 2)] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide

private theorem k22_valid : isValidGraph 4 [(0, 2), (0, 3), (1, 2), (1, 3)] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> omega
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

private theorem part6_ex12 (x0 x1 x2 : Int) :
    spinorIG 3 (completeEdges 3) (vec3 x0 x1 x2) = 4 * (x0 - x1) * (x0 - x2) * (x1 - x2) ∧
    spinorIG 3 [(0, 1), (0, 2)] (vec3 x0 x1 x2) = 2 * (x0 - x1) * (x0 - x2) := by
  have hvec : ∀ v, v < 3 → vec3 x0 x1 x2 v = vec4 x0 x1 x2 0 v := by
    intro v hv; match v with | 0 => rfl | 1 => rfl | 2 => rfl
  constructor
  · rw [spinorIG_congr_lt 3 (completeEdges 3) (part5_complete_valid 3) _ _ hvec]
    rw [← poly4Eval_spinorIGPoly4 3 (completeEdges 3) (part5_complete_valid 3) x0 x1 x2 0]
    rw [k3_poly4_eq]
    simp only [expectedK3, pX0, pX1, pX2, poly4Eval_mul, poly4Eval_sub, poly4Eval_const,
               poly4Eval_var, vec4, Int.mul_assoc]
  · rw [spinorIG_congr_lt 3 [(0, 1), (0, 2)] p3_valid _ _ hvec]
    rw [← poly4Eval_spinorIGPoly4 3 [(0, 1), (0, 2)] p3_valid x0 x1 x2 0]
    rw [p3_poly4_eq]
    simp only [expectedP3, pX0, pX1, pX2, poly4Eval_mul, poly4Eval_sub, poly4Eval_const,
               poly4Eval_var, vec4, Int.mul_assoc]

private theorem part6_ex34 (x0 x1 x2 x3 : Int) :
    spinorIG 4 (completeEdges 4) (vec4 x0 x1 x2 x3) =
      144 * (x0 - x1) * (x0 - x2) * (x0 - x3) * (x1 - x2) * (x1 - x3) * (x2 - x3) ∧
    spinorIG 4 [(0, 2), (0, 3), (1, 2), (1, 3)] (vec4 x0 x1 x2 x3) =
      16 * x0 ^ 2 * x1 ^ 2 - 16 * x0 ^ 2 * x1 * x2 - 16 * x0 ^ 2 * x1 * x3 +
      2 * x0 ^ 2 * x2 ^ 2 + 12 * x0 ^ 2 * x2 * x3 + 2 * x0 ^ 2 * x3 ^ 2 -
      16 * x0 * x1 ^ 2 * x2 - 16 * x0 * x1 ^ 2 * x3 + 12 * x0 * x1 * x2 ^ 2 +
      40 * x0 * x1 * x2 * x3 + 12 * x0 * x1 * x3 ^ 2 - 16 * x0 * x2 ^ 2 * x3 -
      16 * x0 * x2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2 + 12 * x1 ^ 2 * x2 * x3 +
      2 * x1 ^ 2 * x3 ^ 2 - 16 * x1 * x2 ^ 2 * x3 - 16 * x1 * x2 * x3 ^ 2 +
      16 * x2 ^ 2 * x3 ^ 2 := by
  constructor
  · rw [← poly4Eval_spinorIGPoly4 4 (completeEdges 4) (part5_complete_valid 4) x0 x1 x2 x3]
    rw [k4_poly4_eq]
    simp only [expectedK4, pX0, pX1, pX2, pX3, poly4Eval_mul, poly4Eval_sub, poly4Eval_const,
               poly4Eval_var, vec4, Int.mul_assoc]
  · rw [← poly4Eval_spinorIGPoly4 4 [(0, 2), (0, 3), (1, 2), (1, 3)] k22_valid x0 x1 x2 x3]
    rw [k22_poly4_eq]
    simp only [expectedK22, pX0, pX1, pX2, pX3, poly4Eval_add, poly4Eval_sub, poly4Eval_mul,
               poly4Eval_const, poly4Eval_var, vec4]
    have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    simp only [hsq, Int.mul_assoc]
    have m1 : x0 * (x1 * (x1 * x2)) = x0 * (x1 * x1 * x2) := by rw [Int.mul_assoc]
    have m2 : x0 * (x1 * (x1 * x3)) = x0 * (x1 * x1 * x3) := by rw [Int.mul_assoc]
    have m3 : x0 * (x2 * (x2 * x3)) = x0 * (x2 * x2 * x3) := by rw [Int.mul_assoc]
    have m4 : x1 * (x2 * (x2 * x3)) = x1 * (x2 * x2 * x3) := by rw [Int.mul_assoc]
    omega

end OMA.P_mo_382335

theorem OMA.solution : type_of% @OMA.S_mo_382335.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n edges hv x y
    exact ⟨OMA.P_mo_382335.part1_spinor_eq_perm n edges hv x y,
           OMA.P_mo_382335.part1_spinor_eq_perm n edges hv (fun _ => 1) x⟩
  · intro n pre i j post hv x y
    exact ⟨OMA.P_mo_382335.part2_flip_edge n pre i j post hv x y,
           OMA.P_mo_382335.part2_flip_edge n pre i j post hv (fun _ => 1) x⟩
  · exact OMA.P_mo_382335.part2_homog_trans
  · exact OMA.P_mo_382335.part2_gl2
  · exact OMA.P_mo_382335.part2_projective_scaling
  · intro n edges σ σInv hv hauto x y
    exact ⟨OMA.P_mo_382335.part3_graph_auto n edges hv σ σInv hauto x y,
           OMA.P_mo_382335.part3_graph_auto n edges hv σ σInv hauto (fun _ => 1) x⟩
  · intro n1 n2 edges1 edges2 hv1 hv2 x y
    exact ⟨OMA.P_mo_382335.part4_disjoint_union n1 n2 edges1 edges2 hv1 hv2 x y,
           OMA.P_mo_382335.part4_disjoint_union n1 n2 edges1 edges2 hv1 hv2 (fun _ => 1) x⟩
  · exact OMA.P_mo_382335.part5_complete_valid
  · exact OMA.P_mo_382335.part5_complete_alt
  · exact OMA.P_mo_382335.part6_ex12
  · exact OMA.P_mo_382335.part6_ex34
