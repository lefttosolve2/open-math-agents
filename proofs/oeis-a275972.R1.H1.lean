import OMAReductions.R_oeis_a275972_R1

/- The sorting argument uses reductions/oeis-a275972.R1.lean (Apache-2.0). -/

namespace FourParts

private def Good (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

private theorem good_insert (s : Finset ℕ) (x : ℕ) (hx : x ∉ s) :
    Good (insert x s) ↔ Good s ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id ≠ x + B.sum id := by
  have fresh {T} (h : T ∈ s.powerset) : x ∉ T :=
    fun hm ↦ hx (Finset.mem_powerset.mp h hm)
  have hs {T} (h : T ∈ s.powerset) : (insert x T).sum id = x + T.sum id := by
    simp [Finset.sum_insert, fresh h]
  have diff {A B} (h : A ∈ s.powerset) : A ≠ insert x B :=
    fun e ↦ fresh h (e ▸ Finset.mem_insert_self _ _)
  have inj {A B : Finset ℕ} (hA : A ∈ s.powerset) (hB : B ∈ s.powerset)
      (e : insert x A = insert x B) : A = B := by
    simpa [fresh hA, fresh hB] using congrArg (fun t : Finset ℕ ↦ t.erase x) e
  simp only [Good, Finset.powerset_insert, Finset.forall_mem_union, Finset.forall_mem_image]
  constructor
  · intro h
    exact ⟨fun A ha B hb ↦ (h.1 A ha).1 B hb, fun A ha B hb e ↦
      diff ha ((h.1 A ha).2 hb (by rw [hs hb]; exact e))⟩
  · rintro ⟨h, f⟩
    refine ⟨fun A ha ↦ ⟨h A ha, fun B hb e ↦ ?_⟩,
      fun A ha ↦ ⟨fun B hb e ↦ ?_, fun B hb e ↦ ?_⟩⟩
    · exact False.elim (f A ha B hb (by rwa [hs hb] at e))
    · exact False.elim (f B hb A ha (by rw [hs ha] at e; exact e.symm))
    · rw [hs ha, hs hb] at e
      rw [h A ha B hb (by omega)]

private def Allowed (a b c d : ℕ) : Prop :=
  a + b ≠ c ∧ a + b ≠ d ∧ a + c ≠ d ∧ b + c ≠ d ∧
    a + d ≠ b + c ∧ a + b + c ≠ d

set_option maxHeartbeats 900000 in
private theorem good_four {a b c d : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) : Good {a,b,c,d} ↔ Allowed a b c d := by
  have ab : a ≠ b := by omega
  have ac : a ≠ c := by omega
  have ad : a ≠ d := by omega
  have bc : b ≠ c := by omega
  have bd : b ≠ d := by omega
  have cd : c ≠ d := by omega
  have e : Good ∅ := by simp [Good]
  have gd : Good {d} := by
    change Good (insert d ∅)
    rw [good_insert _ _ (by simp)]
    simp [e]; omega
  rw [good_insert _ a (by simp [ab, ac, ad]), good_insert _ b (by simp [bc, bd]),
    good_insert _ c (by simp [cd])]
  simp only [gd, true_and, Finset.powerset_insert, Finset.forall_mem_union,
    Finset.forall_mem_image]
  simp [Finset.sum_insert, bc, bd, cd, Allowed]
  omega

private def parts (n : ℕ) := (((Finset.Icc 1 n).powerset.filter (fun s =>
      s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter
        (fun s => s.card = 4))

private noncomputable def mass {α : Type} (P : α → Prop) := ENat.card {v // P v}

private theorem mass_congr {α β : Type} {P : α → Prop} {Q : β → Prop} (e : α ≃ β)
    (h : ∀ v, P v ↔ Q (e v)) : mass P = mass Q :=
  ENat.card_congr (e.subtypeEquiv h)

private theorem mass_iff {α : Type} {P Q : α → Prop} (h : ∀ v, P v ↔ Q v) :
    mass P = mass Q := mass_congr (Equiv.refl _) h

private theorem mass_empty {α : Type} {P : α → Prop} (h : ∀ v, ¬ P v) : mass P = 0 := by
  let : IsEmpty {v // P v} := ⟨fun x ↦ h x.1 x.2⟩
  let : Fintype {v // P v} := Fintype.ofIsEmpty
  simp [mass]

private theorem mass_sum {α β : Type} (P : α ⊕ β → Prop) :
    mass P = mass (fun v ↦ P (.inl v)) + mass (fun v ↦ P (.inr v)) := by
  exact (ENat.card_congr (Equiv.subtypeSum (p := P))).trans (ENat.card_sum _ _)

private def Shape : List ℕ → Type
  | [] => Unit
  | _ :: ws => ℕ × Shape ws

private def weight : (ws : List ℕ) → Shape ws → ℕ
  | [], _ => 0
  | w :: ws, (x,v) => w*x + weight ws v

private def addCoin (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if 0 < w ∧ w ≤ n then f n + addCoin w f (n-w) else f n
termination_by n
decreasing_by omega

private def ways : List ℕ → ℕ → ℕ
  | [] => fun n ↦ if n = 0 then 1 else 0
  | w :: ws => addCoin w (ways ws)

private def zeroSucc (α : Type) : α ⊕ (ℕ × α) ≃ ℕ × α where
  toFun := Sum.elim (fun v ↦ (0,v)) (fun v ↦ (v.1+1,v.2))
  invFun := fun | (0,v) => .inl v | (n+1,v) => .inr (n,v)
  left_inv := by rintro (a|⟨n,a⟩) <;> rfl
  right_inv := by rintro ⟨(_|n),a⟩ <;> rfl

private theorem mass_ways (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) (n : ℕ) :
    mass (fun v ↦ weight ws v = n) = (ways ws n : ℕ∞) := by
  induction ws generalizing n with
  | nil =>
    by_cases h : n = 0
    · subst n
      simp [mass, Shape, weight, ways]
    · rw [mass_empty (by simp [weight, Ne.symm h])]
      simp [ways, h]
  | cons w ws ih =>
    have hw' : 0 < w := hw w (by simp)
    have ht := ih (fun u hu ↦ hw u (by simp [hu]))
    induction n using Nat.strong_induction_on with
    | h n hn =>
      let P := fun v : Shape (w::ws) ↦ weight (w::ws) v = n
      change mass P = (addCoin w (ways ws) n : ℕ∞)
      rw [← mass_congr (zeroSucc (Shape ws)) (Q := P) (P := fun v ↦ P (zeroSucc _ v)) (fun _ ↦ Iff.rfl),
        mass_sum]
      change mass (fun v ↦ w*0 + weight ws v = n) +
        mass (fun v : ℕ × Shape ws ↦ w*(v.1+1) + weight ws v.2 = n) = _
      simp only [Nat.mul_zero, Nat.zero_add, ht, addCoin.eq_def w (ways ws) n]
      split
      · rename_i h
        erw [mass_iff (P := fun v : ℕ × Shape ws ↦ w*(v.1+1) + weight ws v.2 = n) (Q := fun v ↦ weight (w::ws) v = n-w) (by
          rintro ⟨x,v⟩; simp only [weight, Nat.mul_add, Nat.mul_one]; omega),
          hn (n-w) (by omega)]
        simp [ways]
      · rename_i h
        rw [mass_empty (P := fun v : ℕ × Shape ws ↦ w*(v.1+1) + weight ws v.2 = n) (by rintro ⟨x,v⟩; simp only [Nat.mul_add, Nat.mul_one]; omega),
          add_zero]

private def quad (n : ℕ) : ℕ × ℕ × ℕ × ℕ × Unit → Prop
  | (a,b,c,d,_) => 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      a+b+c+d = n ∧ Allowed a b c d

private theorem sorted_four {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a,b,c,d} : Finset ℕ).sort = [a,b,c,d] := by
  rw [Finset.sort_insert (r := (· ≤ ·)) (a := a) (s := {b,c,d}) (by simp; omega) (by simp; omega)]
  rw [Finset.sort_insert (r := (· ≤ ·)) (a := b) (s := {c,d}) (by simp; omega) (by simp; omega)]
  rw [Finset.sort_insert (r := (· ≤ ·)) (a := c) (s := {d}) (by simp; omega) (by simp; omega)]
  simp

private theorem mem_parts (n : ℕ) {s : Finset ℕ} : s ∈ parts n ↔
    s ⊆ Finset.Icc 1 n ∧ s.sum id = n ∧ Good s ∧ s.card = 4 := by
  simp only [parts, Finset.mem_filter, Finset.mem_powerset, Good]
  tauto

private theorem mass_quad (n : ℕ) : (↑(parts n).card : ℕ∞) = mass (quad n) := by
  let f : {v // quad n v} → ↥(parts n) := fun
    | ⟨(a,b,c,d,()), ha,hab,hbc,hcd,hs,hg⟩ =>
      ⟨{a,b,c,d}, by
        apply (mem_parts n).2
        have ab : a ≠ b := by omega
        have ac : a ≠ c := by omega
        have ad : a ≠ d := by omega
        have bc : b ≠ c := by omega
        have bd : b ≠ d := by omega
        have cd : c ≠ d := by omega
        refine ⟨?_, ?_, (good_four ha hab hbc hcd).2 hg, ?_⟩
        · simp [Finset.insert_subset_iff]; omega
        · simp [Finset.sum_insert, ab, ac, ad, bc, bd, cd]; omega
        · simp [ab, ac, ad, bc, bd, cd]⟩
  have hi : Function.Injective f := by
    rintro ⟨⟨a,b,c,d,⟨⟩⟩,ha,hab,hbc,hcd,hs,hg⟩ ⟨⟨e,g,h,i,⟨⟩⟩,he,heg,hgh,hhi,_,_⟩ hq
    have hlist := congrArg (fun s : ↥(parts n) ↦ s.val.sort) hq
    change ({a,b,c,d} : Finset ℕ).sort = ({e,g,h,i} : Finset ℕ).sort at hlist
    rw [sorted_four hab hbc hcd, sorted_four heg hgh hhi] at hlist
    apply Subtype.ext
    simpa using hlist
  have hu : Function.Surjective f := by
    rintro ⟨s,hs⟩
    obtain ⟨hb,ht,hg,hc⟩ := (mem_parts n).1 hs
    have hlen := Finset.length_sort (r := (· ≤ ·)) (s := s)
    have hset := Finset.sort_toFinset (r := (· ≤ ·)) s
    have horder := (Finset.sortedLT_sort s).pairwise
    generalize h : s.sort = l at hlen hset horder
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, l = [a,b,c,d] := by
      rcases l with _ | ⟨a,l⟩ <;> simp_all only [List.length_nil, List.length_cons] <;> try omega
      rcases l with _ | ⟨b,l⟩ <;> simp_all only [List.length_nil, List.length_cons] <;> try omega
      rcases l with _ | ⟨c,l⟩ <;> simp_all only [List.length_nil, List.length_cons] <;> try omega
      rcases l with _ | ⟨d,l⟩ <;> simp_all only [List.length_nil, List.length_cons] <;> try omega
      cases l <;> simp_all
    simp at hset horder
    rw [← hset] at hb ht hg
    have hab : a < b := by tauto
    have hbc : b < c := by tauto
    have hcd : c < d := by tauto
    simp [Finset.insert_subset_iff] at hb
    have ha : 0 < a := by omega
    simp [Finset.sum_insert, show a ≠ b by omega, show a ≠ c by omega,
      show a ≠ d by omega, show b ≠ c by omega, show b ≠ d by omega,
      show c ≠ d by omega] at ht
    refine ⟨⟨(a,b,c,d,()), ha, hab, hbc, hcd, by omega, (good_four ha hab hbc hcd).1 hg⟩,
      Subtype.ext hset⟩
  simpa [mass] using (ENat.card_congr (Equiv.ofBijective f ⟨hi, hu⟩)).symm

private def gap (n : ℕ) : ℕ × ℕ × ℕ × ℕ × Unit → Prop
  | (u,v,w,t,_) => quad n (u+1,u+v+2,u+v+w+3,u+v+w+t+4,())

private theorem gap_eq (n : ℕ) : mass (quad n) = mass (gap n) := by
  apply ENat.card_congr
  refine {
    toFun := fun ⟨(a,b,c,d,_),_⟩ ↦ ⟨(a-1,b-a-1,c-b-1,d-c-1,()), ?_⟩
    invFun := fun ⟨(u,v,w,t,_), h⟩ ↦ ⟨(u+1,u+v+2,u+v+w+3,u+v+w+t+4,()), h⟩
    left_inv := ?_
    right_inv := ?_
  }
  · rename_i h
    simp only [gap, quad, Allowed] at *
    omega
  · rintro ⟨⟨a,b,c,d,⟨⟩⟩, h⟩
    simp only [quad] at h
    apply Subtype.ext
    simp only [Prod.mk.injEq, and_true]
    omega
  · rintro ⟨⟨u,v,w,t,⟨⟩⟩, h⟩
    apply Subtype.ext
    simp only [Prod.mk.injEq, and_true]
    omega

private def term (ws : List ℕ) (n : ℕ) := if ws.sum ≤ n then ways ws (n-ws.sum) else 0

private theorem mass_term (ws : List ℕ) (h : ∀ w ∈ ws, 0 < w) (n : ℕ) :
    mass (fun v ↦ weight ws v + ws.sum = n) = (term ws n : ℕ∞) := by
  unfold term
  split
  · rename_i hle
    exact (mass_iff (fun v ↦ by omega)).trans (mass_ways ws h (n-ws.sum))
  · rename_i hlt
    exact mass_empty (fun v ↦ by omega)

private theorem mass_cut {A B C U : Type} (e : A ⊕ B ⊕ C ≃ U) (P : U → Prop) :
    mass P = mass (fun x ↦ P (e (.inl x))) +
      (mass (fun x ↦ P (e (.inr (.inl x)))) + mass (fun x ↦ P (e (.inr (.inr x))))) := by
  rw [← mass_congr e (P := fun v ↦ P (e v)) (Q := P) (fun _ ↦ Iff.rfl), mass_sum,
    mass_sum (fun x ↦ P (e (.inr x)))]

private def cut403 : (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × Unit) ≃ (ℕ × ℕ × ℕ × ℕ × Unit) where
  toFun
    | .inl (x,y,z,t,()) => (x,y,z,x+t+1,())
    | .inr (.inl (x,y,z,t,())) => (t+x+1,y,z,t,())
    | .inr (.inr (x,y,z,())) => (x,y,z,x,())
  invFun := fun (x,y,z,t,()) ↦
    if x < t then .inl (x,y,z,t-x-1,())
    else if t < x then .inr (.inl (x-t-1,y,z,t,()))
    else .inr (.inr (x,y,z,()))
  left_inv := by
    rintro (⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,⟨⟩⟩) <;> dsimp <;> split_ifs <;> (try simp_all) <;> omega
  right_inv := by
    rintro ⟨x,y,z,t,⟨⟩⟩
    dsimp
    split_ifs <;> (try simp_all) <;> omega

private def cut413 : (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × Unit) ≃ (ℕ × ℕ × ℕ × ℕ × Unit) where
  toFun
    | .inl (x,y,z,t,()) => (x,y,z,y+t+1,())
    | .inr (.inl (x,y,z,t,())) => (x,t+y+1,z,t,())
    | .inr (.inr (x,y,z,())) => (x,y,z,y,())
  invFun := fun (x,y,z,t,()) ↦
    if y < t then .inl (x,y,z,t-y-1,())
    else if t < y then .inr (.inl (x,y-t-1,z,t,()))
    else .inr (.inr (x,y,z,()))
  left_inv := by
    rintro (⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,⟨⟩⟩) <;> dsimp <;> split_ifs <;> (try simp_all) <;> omega
  right_inv := by
    rintro ⟨x,y,z,t,⟨⟩⟩
    dsimp
    split_ifs <;> (try simp_all) <;> omega

private def cut402 : (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × Unit) ≃ (ℕ × ℕ × ℕ × ℕ × Unit) where
  toFun
    | .inl (x,y,z,t,()) => (x,y,x+z+1,t,())
    | .inr (.inl (x,y,z,t,())) => (z+x+1,y,z,t,())
    | .inr (.inr (x,y,t,())) => (x,y,x,t,())
  invFun := fun (x,y,z,t,()) ↦
    if x < z then .inl (x,y,z-x-1,t,())
    else if z < x then .inr (.inl (x-z-1,y,z,t,()))
    else .inr (.inr (x,y,t,()))
  left_inv := by
    rintro (⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,t,⟨⟩⟩|⟨x,y,t,⟨⟩⟩) <;> dsimp <;> split_ifs <;> (try simp_all) <;> omega
  right_inv := by
    rintro ⟨x,y,z,t,⟨⟩⟩
    dsimp
    split_ifs <;> (try simp_all) <;> omega

private def cut423 : (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × Unit) ≃ (ℕ × ℕ × ℕ × ℕ × Unit) where
  toFun
    | .inl (x,y,z,t,()) => (x,y,z,z+t+1,())
    | .inr (.inl (x,y,z,t,())) => (x,y,t+z+1,t,())
    | .inr (.inr (x,y,z,())) => (x,y,z,z,())
  invFun := fun (x,y,z,t,()) ↦
    if z < t then .inl (x,y,z,t-z-1,())
    else if t < z then .inr (.inl (x,y,z-t-1,t,()))
    else .inr (.inr (x,y,z,()))
  left_inv := by
    rintro (⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,⟨⟩⟩) <;> dsimp <;> split_ifs <;> (try simp_all) <;> omega
  right_inv := by
    rintro ⟨x,y,z,t,⟨⟩⟩
    dsimp
    split_ifs <;> (try simp_all) <;> omega

private def cut401 : (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × Unit) ≃ (ℕ × ℕ × ℕ × ℕ × Unit) where
  toFun
    | .inl (x,y,z,t,()) => (x,x+y+1,z,t,())
    | .inr (.inl (x,y,z,t,())) => (y+x+1,y,z,t,())
    | .inr (.inr (x,z,t,())) => (x,x,z,t,())
  invFun := fun (x,y,z,t,()) ↦
    if x < y then .inl (x,y-x-1,z,t,())
    else if y < x then .inr (.inl (x-y-1,y,z,t,()))
    else .inr (.inr (x,z,t,()))
  left_inv := by
    rintro (⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,t,⟨⟩⟩|⟨x,z,t,⟨⟩⟩) <;> dsimp <;> split_ifs <;> (try simp_all) <;> omega
  right_inv := by
    rintro ⟨x,y,z,t,⟨⟩⟩
    dsimp
    split_ifs <;> (try simp_all) <;> omega

private def cut412 : (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × Unit) ≃ (ℕ × ℕ × ℕ × ℕ × Unit) where
  toFun
    | .inl (x,y,z,t,()) => (x,y,y+z+1,t,())
    | .inr (.inl (x,y,z,t,())) => (x,z+y+1,z,t,())
    | .inr (.inr (x,y,t,())) => (x,y,y,t,())
  invFun := fun (x,y,z,t,()) ↦
    if y < z then .inl (x,y,z-y-1,t,())
    else if z < y then .inr (.inl (x,y-z-1,z,t,()))
    else .inr (.inr (x,y,t,()))
  left_inv := by
    rintro (⟨x,y,z,t,⟨⟩⟩|⟨x,y,z,t,⟨⟩⟩|⟨x,y,t,⟨⟩⟩) <;> dsimp <;> split_ifs <;> (try simp_all) <;> omega
  right_inv := by
    rintro ⟨x,y,z,t,⟨⟩⟩
    dsimp
    split_ifs <;> (try simp_all) <;> omega

private def region00 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := gap n (cut403 (.inl v))
private def region000 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region00 n (cut413 (.inl v))
private def region0000 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region000 n (cut402 (.inl v))
private def region00000 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0000 n (cut403 (.inl v))
private def region00001 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0000 n (cut403 (.inr (.inl v)))
private def region00002 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region0000 n (cut403 (.inr (.inr v)))
private def region0001 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region000 n (cut402 (.inr (.inl v)))
private def region00010 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0001 n (cut403 (.inl v))
private def region000100 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region00010 n (cut423 (.inl v))
private def region000101 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region00010 n (cut423 (.inr (.inl v)))
private def region000102 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region00010 n (cut423 (.inr (.inr v)))
private def region00011 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0001 n (cut403 (.inr (.inl v)))
private def region00012 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region0001 n (cut403 (.inr (.inr v)))
private def region0002 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region000 n (cut402 (.inr (.inr v)))
private def region001 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region00 n (cut413 (.inr (.inl v)))
private def region0010 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region001 n (cut401 (.inl v))
private def region00100 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0010 n (cut402 (.inl v))
private def region00101 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0010 n (cut402 (.inr (.inl v)))
private def region00102 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region0010 n (cut402 (.inr (.inr v)))
private def region0011 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region001 n (cut401 (.inr (.inl v)))
private def region00110 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0011 n (cut402 (.inl v))
private def region001100 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region00110 n (cut412 (.inl v))
private def region001101 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region00110 n (cut412 (.inr (.inl v)))
private def region001102 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region00110 n (cut412 (.inr (.inr v)))
private def region00111 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0011 n (cut402 (.inr (.inl v)))
private def region00112 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region0011 n (cut402 (.inr (.inr v)))
private def region0012 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region001 n (cut401 (.inr (.inr v)))
private def region002 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region00 n (cut413 (.inr (.inr v)))
private def region01 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := gap n (cut403 (.inr (.inl v)))
private def region010 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region01 n (cut402 (.inl v))
private def region0100 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region010 n (cut413 (.inl v))
private def region01000 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0100 n (cut412 (.inl v))
private def region010000 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region01000 n (cut423 (.inl v))
private def region010001 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region01000 n (cut423 (.inr (.inl v)))
private def region010002 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region01000 n (cut423 (.inr (.inr v)))
private def region01001 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0100 n (cut412 (.inr (.inl v)))
private def region01002 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region0100 n (cut412 (.inr (.inr v)))
private def region0101 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region010 n (cut413 (.inr (.inl v)))
private def region01010 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0101 n (cut423 (.inl v))
private def region01011 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region0101 n (cut423 (.inr (.inl v)))
private def region01012 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region0101 n (cut423 (.inr (.inr v)))
private def region0102 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region010 n (cut413 (.inr (.inr v)))
private def region011 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region01 n (cut402 (.inr (.inl v)))
private def region0110 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region011 n (cut413 (.inl v))
private def region0111 (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × Unit) := region011 n (cut413 (.inr (.inl v)))
private def region0112 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region011 n (cut413 (.inr (.inr v)))
private def region012 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := region01 n (cut402 (.inr (.inr v)))
private def region02 (n : ℕ) (v : ℕ × ℕ × ℕ × Unit) := gap n (cut403 (.inr (.inr v)))

private theorem count00000 (n : ℕ) : mass (region00000 n) = ((term [8,4,2,1] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut403, region00000, cut402, region0000, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count00001 (n : ℕ) : mass (region00001 n) = ((term [7,4,2,8] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut403, region00001, cut402, region0000, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count00002 (n : ℕ) : mass (region00002 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut403, region00002, cut402, region0000, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count0000 (n : ℕ) : mass (region0000 n) = (((term [8,4,2,1] n + (term [7,4,2,8] n + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut403 (region0000 n)]
  change mass (region00000 n) + (mass (region00001 n) + mass (region00002 n)) = _
  rw [count00000, count00001, count00002]
  push_cast
  rfl

private theorem count000100 (n : ℕ) : mass (region000100 n) = ((term [6,4,8,1] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut423, region000100, cut403, region00010, cut402, region0001, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count000101 (n : ℕ) : mass (region000101 n) = ((term [6,4,7,8] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut423, region000101, cut403, region00010, cut402, region0001, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count000102 (n : ℕ) : mass (region000102 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut423, region000102, cut403, region00010, cut402, region0001, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count00010 (n : ℕ) : mass (region00010 n) = (((term [6,4,8,1] n + (term [6,4,7,8] n + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut423 (region00010 n)]
  change mass (region000100 n) + (mass (region000101 n) + mass (region000102 n)) = _
  rw [count000100, count000101, count000102]
  push_cast
  rfl

private theorem count00011 (n : ℕ) : mass (region00011 n) = ((term [5,4,7,6] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut403, region00011, cut402, region0001, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count00012 (n : ℕ) : mass (region00012 n) = ((term [6,4,7] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut403, region00012, cut402, region0001, cut413, region000, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count0001 (n : ℕ) : mass (region0001 n) = ((((term [6,4,8,1] n + (term [6,4,7,8] n + 0)) + (term [5,4,7,6] n + term [6,4,7] n)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut403 (region0001 n)]
  change mass (region00010 n) + (mass (region00011 n) + mass (region00012 n)) = _
  rw [count00010, count00011, count00012]
  push_cast
  rfl

private theorem count0002 (n : ℕ) : mass (region0002 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut402, region0002, cut413, region000, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count000 (n : ℕ) : mass (region000 n) = ((((term [8,4,2,1] n + (term [7,4,2,8] n + 0)) + (((term [6,4,8,1] n + (term [6,4,7,8] n + 0)) + (term [5,4,7,6] n + term [6,4,7] n)) + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut402 (region000 n)]
  change mass (region0000 n) + (mass (region0001 n) + mass (region0002 n)) = _
  rw [count0000, count0001, count0002]
  push_cast
  rfl

private theorem count00100 (n : ℕ) : mass (region00100 n) = ((term [10,3,2,4] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut402, region00100, cut401, region0010, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count00101 (n : ℕ) : mass (region00101 n) = ((term [8,3,10,4] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut402, region00101, cut401, region0010, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count00102 (n : ℕ) : mass (region00102 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut402, region00102, cut401, region0010, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count0010 (n : ℕ) : mass (region0010 n) = (((term [10,3,2,4] n + (term [8,3,10,4] n + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut402 (region0010 n)]
  change mass (region00100 n) + (mass (region00101 n) + mass (region00102 n)) = _
  rw [count00100, count00101, count00102]
  push_cast
  rfl

private theorem count001100 (n : ℕ) : mass (region001100 n) = ((term [7,10,2,4] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut412, region001100, cut402, region00110, cut401, region0011, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count001101 (n : ℕ) : mass (region001101 n) = ((term [7,8,10,4] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut412, region001101, cut402, region00110, cut401, region0011, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count001102 (n : ℕ) : mass (region001102 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut412, region001102, cut402, region00110, cut401, region0011, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count00110 (n : ℕ) : mass (region00110 n) = (((term [7,10,2,4] n + (term [7,8,10,4] n + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut412 (region00110 n)]
  change mass (region001100 n) + (mass (region001101 n) + mass (region001102 n)) = _
  rw [count001100, count001101, count001102]
  push_cast
  rfl

private theorem count00111 (n : ℕ) : mass (region00111 n) = ((term [5,8,7,4] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut402, region00111, cut401, region0011, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count00112 (n : ℕ) : mass (region00112 n) = ((term [7,8,4] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut402, region00112, cut401, region0011, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count0011 (n : ℕ) : mass (region0011 n) = ((((term [7,10,2,4] n + (term [7,8,10,4] n + 0)) + (term [5,8,7,4] n + term [7,8,4] n)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut402 (region0011 n)]
  change mass (region00110 n) + (mass (region00111 n) + mass (region00112 n)) = _
  rw [count00110, count00111, count00112]
  push_cast
  rfl

private theorem count0012 (n : ℕ) : mass (region0012 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut401, region0012, cut413, region001, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count001 (n : ℕ) : mass (region001 n) = ((((term [10,3,2,4] n + (term [8,3,10,4] n + 0)) + (((term [7,10,2,4] n + (term [7,8,10,4] n + 0)) + (term [5,8,7,4] n + term [7,8,4] n)) + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut401 (region001 n)]
  change mass (region0010 n) + (mass (region0011 n) + mass (region0012 n)) = _
  rw [count0010, count0011, count0012]
  push_cast
  rfl

private theorem count002 (n : ℕ) : mass (region002 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut413, region002, cut403, region00, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count00 (n : ℕ) : mass (region00 n) = (((((term [8,4,2,1] n + (term [7,4,2,8] n + 0)) + (((term [6,4,8,1] n + (term [6,4,7,8] n + 0)) + (term [5,4,7,6] n + term [6,4,7] n)) + 0)) + (((term [10,3,2,4] n + (term [8,3,10,4] n + 0)) + (((term [7,10,2,4] n + (term [7,8,10,4] n + 0)) + (term [5,8,7,4] n + term [7,8,4] n)) + 0)) + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut413 (region00 n)]
  change mass (region000 n) + (mass (region001 n) + mass (region002 n)) = _
  rw [count000, count001, count002]
  push_cast
  rfl

private theorem count010000 (n : ℕ) : mass (region010000 n) = ((term [6,10,7,5] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut423, region010000, cut412, region01000, cut413, region0100, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count010001 (n : ℕ) : mass (region010001 n) = ((term [6,10,2,7] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut423, region010001, cut412, region01000, cut413, region0100, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count010002 (n : ℕ) : mass (region010002 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut423, region010002, cut412, region01000, cut413, region0100, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count01000 (n : ℕ) : mass (region01000 n) = (((term [6,10,7,5] n + (term [6,10,2,7] n + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut423 (region01000 n)]
  change mass (region010000 n) + (mass (region010001 n) + mass (region010002 n)) = _
  rw [count010000, count010001, count010002]
  push_cast
  rfl

private theorem count01001 (n : ℕ) : mass (region01001 n) = ((term [6,8,10,5] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut412, region01001, cut413, region0100, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count01002 (n : ℕ) : mass (region01002 n) = ((term [6,10,5] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut412, region01002, cut413, region0100, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count0100 (n : ℕ) : mass (region0100 n) = ((((term [6,10,7,5] n + (term [6,10,2,7] n + 0)) + (term [6,8,10,5] n + term [6,10,5] n)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut412 (region0100 n)]
  change mass (region01000 n) + (mass (region01001 n) + mass (region01002 n)) = _
  rw [count01000, count01001, count01002]
  push_cast
  rfl

private theorem count01010 (n : ℕ) : mass (region01010 n) = ((term [6,3,10,8] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut423, region01010, cut413, region0101, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count01011 (n : ℕ) : mass (region01011 n) = ((term [6,3,2,10] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut423, region01011, cut413, region0101, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count01012 (n : ℕ) : mass (region01012 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut423, region01012, cut413, region0101, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count0101 (n : ℕ) : mass (region0101 n) = (((term [6,3,10,8] n + (term [6,3,2,10] n + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut423 (region0101 n)]
  change mass (region01010 n) + (mass (region01011 n) + mass (region01012 n)) = _
  rw [count01010, count01011, count01012]
  push_cast
  rfl

private theorem count0102 (n : ℕ) : mass (region0102 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut413, region0102, cut402, region010, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count010 (n : ℕ) : mass (region010 n) = (((((term [6,10,7,5] n + (term [6,10,2,7] n + 0)) + (term [6,8,10,5] n + term [6,10,5] n)) + ((term [6,3,10,8] n + (term [6,3,2,10] n + 0)) + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut413 (region010 n)]
  change mass (region0100 n) + (mass (region0101 n) + mass (region0102 n)) = _
  rw [count0100, count0101, count0102]
  push_cast
  rfl

private theorem count0110 (n : ℕ) : mass (region0110 n) = ((term [4,8,6,5] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut413, region0110, cut402, region011, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count0111 (n : ℕ) : mass (region0111 n) = ((term [4,3,6,8] n : ℕ) : ℕ∞) := by
  rw [← mass_term _ (by decide) n]
  apply mass_iff
  rintro ⟨x,y,z,t,⟨⟩⟩
  simp only [cut413, region0111, cut402, region011, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed, weight, List.sum_cons, List.sum_nil]
  omega

private theorem count0112 (n : ℕ) : mass (region0112 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut413, region0112, cut402, region011, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count011 (n : ℕ) : mass (region011 n) = (((term [4,8,6,5] n + (term [4,3,6,8] n + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut413 (region011 n)]
  change mass (region0110 n) + (mass (region0111 n) + mass (region0112 n)) = _
  rw [count0110, count0111, count0112]
  push_cast
  rfl

private theorem count012 (n : ℕ) : mass (region012 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut402, region012, cut403, region01, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count01 (n : ℕ) : mass (region01 n) = ((((((term [6,10,7,5] n + (term [6,10,2,7] n + 0)) + (term [6,8,10,5] n + term [6,10,5] n)) + ((term [6,3,10,8] n + (term [6,3,2,10] n + 0)) + 0)) + ((term [4,8,6,5] n + (term [4,3,6,8] n + 0)) + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut402 (region01 n)]
  change mass (region010 n) + (mass (region011 n) + mass (region012 n)) = _
  rw [count010, count011, count012]
  push_cast
  rfl

private theorem count02 (n : ℕ) : mass (region02 n) = ((0 : ℕ) : ℕ∞) := by
  apply mass_empty
  rintro ⟨x,y,z,⟨⟩⟩
  simp only [cut403, region02, Equiv.coe_fn_mk, gap, quad, Allowed]
  omega

private theorem count0 (n : ℕ) : mass (gap n) = ((((((term [8,4,2,1] n + (term [7,4,2,8] n + 0)) + (((term [6,4,8,1] n + (term [6,4,7,8] n + 0)) + (term [5,4,7,6] n + term [6,4,7] n)) + 0)) + (((term [10,3,2,4] n + (term [8,3,10,4] n + 0)) + (((term [7,10,2,4] n + (term [7,8,10,4] n + 0)) + (term [5,8,7,4] n + term [7,8,4] n)) + 0)) + 0)) + (((((term [6,10,7,5] n + (term [6,10,2,7] n + 0)) + (term [6,8,10,5] n + term [6,10,5] n)) + ((term [6,3,10,8] n + (term [6,3,2,10] n + 0)) + 0)) + ((term [4,8,6,5] n + (term [4,3,6,8] n + 0)) + 0)) + 0)) : ℕ) : ℕ∞) := by
  rw [mass_cut cut403 (gap n)]
  change mass (region00 n) + (mass (region01 n) + mass (region02 n)) = _
  rw [count00, count01, count02]
  push_cast
  rfl

private def total (n : ℕ) := term [8,4,2,1] n + term [7,4,2,8] n + term [6,4,8,1] n + term [6,4,7,8] n + term [5,4,7,6] n + term [6,4,7] n + term [10,3,2,4] n + term [8,3,10,4] n + term [7,10,2,4] n + term [7,8,10,4] n + term [5,8,7,4] n + term [7,8,4] n + term [6,10,7,5] n + term [6,10,2,7] n + term [6,8,10,5] n + term [6,10,5] n + term [6,3,10,8] n + term [6,3,2,10] n + term [4,8,6,5] n + term [4,3,6,8] n

private theorem parts_eq (n : ℕ) : (parts n).card = total n := by
  have h := (mass_quad n).trans ((gap_eq n).trans (count0 n))
  exact_mod_cast (h.trans (by unfold total; push_cast; ring : _ = (total n : ℕ∞)))


private def zways (ws : List ℕ) (n : ℤ) : ℤ := if n < 0 then 0 else ways ws n.toNat

private def diff (w : ℕ) (f : ℤ → ℤ) (n : ℤ) := f n - f (n-w)

private def diffs : List ℕ → (ℤ → ℤ) → ℤ → ℤ
  | [], f => f
  | w :: ws, f => diff w (diffs ws f)

private theorem diff_comm (a b : ℕ) (f : ℤ → ℤ) : diff a (diff b f) = diff b (diff a f) := by
  funext n
  simp only [diff, sub_right_comm n (a : ℤ) b]
  ring

private theorem diffs_diff (ps : List ℕ) (w : ℕ) (f : ℤ → ℤ) :
    diffs ps (diff w f) = diff w (diffs ps f) := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp only [diffs, ih, diff_comm a w]

private theorem diffs_perm {ps qs : List ℕ} (h : ps.Perm qs) (f : ℤ → ℤ) :
    diffs ps f = diffs qs f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [diffs, ih]
  | swap a b l => exact diff_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem diff_coin (w : ℕ) (hw : 0 < w) (ws : List ℕ) :
    diff w (zways (w::ws)) = zways ws := by
  funext n
  dsimp only [diff, zways, ways]
  by_cases h : n < 0
  · simp [h, show n - w < 0 by omega]
  · rw [if_neg h, if_neg h, addCoin.eq_def w _ n.toNat]
    by_cases hle : w ≤ n.toNat
    · rw [if_pos ⟨hw, hle⟩, if_neg (by omega)]
      have ha : (n-w).toNat = n.toNat-w := by omega
      simp [ha]
    · rw [if_neg (by omega), if_pos (by omega), sub_zero]

private def bounded (f : ℤ → ℤ) (b : ℤ) := ∀ n, b < n → f n = 0

private theorem bound_diff {f : ℤ → ℤ} {b : ℤ} (h : bounded f b) (w : ℕ) :
    bounded (diff w f) (b+w) := fun n hn ↦ by
  rw [diff, h n (by omega), h (n-w) (by omega), sub_zero]

private theorem bound_step {f : ℤ → ℤ} {b : ℤ} {w : ℕ} (h : bounded (diff w f) b)
    (k : ℕ) : bounded (diff ((k+1)*w) f) (b + k*w) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro n hn
    have h' := h n (by push_cast at hn; nlinarith)
    have h'' := ih (n-w) (by push_cast at hn; nlinarith)
    simp only [diff] at *
    have he : n - ((k+1+1)*w : ℕ) = n - w - ((k+1)*w : ℕ) := by push_cast; ring
    rw [he]
    omega

private theorem bound_coin (w k : ℕ) (hw : 0 < w) {ps ws : List ℕ} {b : ℤ}
    (h : bounded (diffs ps (zways ws)) b) :
    bounded (diffs (((k+1)*w)::ps) (zways (w::ws))) (b+k*w) := by
  apply bound_step
  simpa only [← diffs_diff, diff_coin w hw] using h

private theorem bound_nil : bounded (zways []) 0 := by
  intro n hn
  simp [zways, ways, show ¬ n < 0 by omega, show n.toNat ≠ 0 by omega]

private def zterm (ws : List ℕ) (n : ℤ) := zways ws (n - ws.sum)

private theorem zterm_nat (ws : List ℕ) (n : ℕ) : zterm ws n = term ws n := by
  simp only [zterm, zways, term]
  split_ifs <;> try omega
  congr 2
  omega

private theorem diffs_shift (ps : List ℕ) (f : ℤ → ℤ) (t : ℤ) :
    diffs ps (fun n ↦ f (n+t)) = fun n ↦ diffs ps f (n+t) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [diffs, ih, diff]
    funext n
    simp only [diff]
    rw [show n - a + t = n + t - a by ring]

private theorem bound_term (ps : List ℕ) (ws : List ℕ) (b : ℤ)
    (h : bounded (diffs ps (zways ws)) b) : bounded (diffs ps (zterm ws)) (b+ws.sum) := by
  change bounded (diffs ps (fun n ↦ zways ws (n + -(ws.sum : ℤ)))) _
  rw [diffs_shift]
  exact fun n hn ↦ h _ (by omega)

private theorem diffs_add (ps : List ℕ) (f g : ℤ → ℤ) :
    diffs ps (fun n ↦ f n + g n) = fun n ↦ diffs ps f n + diffs ps g n := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [diffs, ih, diff]
    funext n
    simp only [diff]
    ring

private theorem diffs_sub (ps : List ℕ) (f g : ℤ → ℤ) :
    diffs ps (fun n ↦ f n - g n) = fun n ↦ diffs ps f n - diffs ps g n := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [diffs, ih, diff]
    funext n
    simp only [diff]
    ring

/- The four differences with lags 30, 42, 24 and 20 kill the counts above 116.
In each cone, assign its weights to distinct divisible lags. -/

private theorem tail0 : bounded (diffs [30,42,24,20] (zterm [8,4,2,1])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [24,20,30,42]) (by decide)]
  exact bound_term _ _ _ (bound_coin 8 2 (by decide) (ps := [20,30,42]) (ws := [4,2,1]) (bound_coin 4 4 (by decide) (ps := [30,42]) (ws := [2,1]) (bound_coin 2 14 (by decide) (ps := [42]) (ws := [1]) (bound_coin 1 41 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail1 : bounded (diffs [30,42,24,20] (zterm [7,4,2,8])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [42,20,30,24]) (by decide)]
  exact bound_term _ _ _ (bound_coin 7 5 (by decide) (ps := [20,30,24]) (ws := [4,2,8]) (bound_coin 4 4 (by decide) (ps := [30,24]) (ws := [2,8]) (bound_coin 2 14 (by decide) (ps := [24]) (ws := [8]) (bound_coin 8 2 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail2 : bounded (diffs [30,42,24,20] (zterm [6,4,8,1])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,20,24,42]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 4 (by decide) (ps := [20,24,42]) (ws := [4,8,1]) (bound_coin 4 4 (by decide) (ps := [24,42]) (ws := [8,1]) (bound_coin 8 2 (by decide) (ps := [42]) (ws := [1]) (bound_coin 1 41 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail3 : bounded (diffs [30,42,24,20] (zterm [6,4,7,8])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,20,42,24]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 4 (by decide) (ps := [20,42,24]) (ws := [4,7,8]) (bound_coin 4 4 (by decide) (ps := [42,24]) (ws := [7,8]) (bound_coin 7 5 (by decide) (ps := [24]) (ws := [8]) (bound_coin 8 2 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail4 : bounded (diffs [30,42,24,20] (zterm [5,4,7,6])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,20,42,24]) (by decide)]
  exact bound_term _ _ _ (bound_coin 5 5 (by decide) (ps := [20,42,24]) (ws := [4,7,6]) (bound_coin 4 4 (by decide) (ps := [42,24]) (ws := [7,6]) (bound_coin 7 5 (by decide) (ps := [24]) (ws := [6]) (bound_coin 6 3 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail5 : bounded (diffs [30,42,24,20] (zterm [6,4,7])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,24,42,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 4 (by decide) (ps := [24,42,20]) (ws := [4,7]) (bound_coin 4 5 (by decide) (ps := [42,20]) (ws := [7]) (bound_coin 7 5 (by decide) (ps := [20]) (ws := []) (bound_diff bound_nil 20))))

private theorem tail6 : bounded (diffs [30,42,24,20] (zterm [10,3,2,4])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,42,24,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 10 2 (by decide) (ps := [42,24,20]) (ws := [3,2,4]) (bound_coin 3 13 (by decide) (ps := [24,20]) (ws := [2,4]) (bound_coin 2 11 (by decide) (ps := [20]) (ws := [4]) (bound_coin 4 4 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail7 : bounded (diffs [30,42,24,20] (zterm [8,3,10,4])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [24,42,30,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 8 2 (by decide) (ps := [42,30,20]) (ws := [3,10,4]) (bound_coin 3 13 (by decide) (ps := [30,20]) (ws := [10,4]) (bound_coin 10 2 (by decide) (ps := [20]) (ws := [4]) (bound_coin 4 4 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail8 : bounded (diffs [30,42,24,20] (zterm [7,10,2,4])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [42,30,24,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 7 5 (by decide) (ps := [30,24,20]) (ws := [10,2,4]) (bound_coin 10 2 (by decide) (ps := [24,20]) (ws := [2,4]) (bound_coin 2 11 (by decide) (ps := [20]) (ws := [4]) (bound_coin 4 4 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail9 : bounded (diffs [30,42,24,20] (zterm [7,8,10,4])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [42,24,30,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 7 5 (by decide) (ps := [24,30,20]) (ws := [8,10,4]) (bound_coin 8 2 (by decide) (ps := [30,20]) (ws := [10,4]) (bound_coin 10 2 (by decide) (ps := [20]) (ws := [4]) (bound_coin 4 4 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail10 : bounded (diffs [30,42,24,20] (zterm [5,8,7,4])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,24,42,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 5 5 (by decide) (ps := [24,42,20]) (ws := [8,7,4]) (bound_coin 8 2 (by decide) (ps := [42,20]) (ws := [7,4]) (bound_coin 7 5 (by decide) (ps := [20]) (ws := [4]) (bound_coin 4 4 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail11 : bounded (diffs [30,42,24,20] (zterm [7,8,4])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [42,24,20,30]) (by decide)]
  exact bound_term _ _ _ (bound_coin 7 5 (by decide) (ps := [24,20,30]) (ws := [8,4]) (bound_coin 8 2 (by decide) (ps := [20,30]) (ws := [4]) (bound_coin 4 4 (by decide) (ps := [30]) (ws := []) (bound_diff bound_nil 30))))

private theorem tail12 : bounded (diffs [30,42,24,20] (zterm [6,10,7,5])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [24,30,42,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 3 (by decide) (ps := [30,42,20]) (ws := [10,7,5]) (bound_coin 10 2 (by decide) (ps := [42,20]) (ws := [7,5]) (bound_coin 7 5 (by decide) (ps := [20]) (ws := [5]) (bound_coin 5 3 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail13 : bounded (diffs [30,42,24,20] (zterm [6,10,2,7])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,20,24,42]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 4 (by decide) (ps := [20,24,42]) (ws := [10,2,7]) (bound_coin 10 1 (by decide) (ps := [24,42]) (ws := [2,7]) (bound_coin 2 11 (by decide) (ps := [42]) (ws := [7]) (bound_coin 7 5 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail14 : bounded (diffs [30,42,24,20] (zterm [6,8,10,5])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [42,24,30,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 6 (by decide) (ps := [24,30,20]) (ws := [8,10,5]) (bound_coin 8 2 (by decide) (ps := [30,20]) (ws := [10,5]) (bound_coin 10 2 (by decide) (ps := [20]) (ws := [5]) (bound_coin 5 3 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail15 : bounded (diffs [30,42,24,20] (zterm [6,10,5])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [42,30,20,24]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 6 (by decide) (ps := [30,20,24]) (ws := [10,5]) (bound_coin 10 2 (by decide) (ps := [20,24]) (ws := [5]) (bound_coin 5 3 (by decide) (ps := [24]) (ws := []) (bound_diff bound_nil 24))))

private theorem tail16 : bounded (diffs [30,42,24,20] (zterm [6,3,10,8])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,42,20,24]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 4 (by decide) (ps := [42,20,24]) (ws := [3,10,8]) (bound_coin 3 13 (by decide) (ps := [20,24]) (ws := [10,8]) (bound_coin 10 1 (by decide) (ps := [24]) (ws := [8]) (bound_coin 8 2 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail17 : bounded (diffs [30,42,24,20] (zterm [6,3,2,10])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [30,42,24,20]) (by decide)]
  exact bound_term _ _ _ (bound_coin 6 4 (by decide) (ps := [42,24,20]) (ws := [3,2,10]) (bound_coin 3 13 (by decide) (ps := [24,20]) (ws := [2,10]) (bound_coin 2 11 (by decide) (ps := [20]) (ws := [10]) (bound_coin 10 1 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail18 : bounded (diffs [30,42,24,20] (zterm [4,8,6,5])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [20,24,42,30]) (by decide)]
  exact bound_term _ _ _ (bound_coin 4 4 (by decide) (ps := [24,42,30]) (ws := [8,6,5]) (bound_coin 8 2 (by decide) (ps := [42,30]) (ws := [6,5]) (bound_coin 6 6 (by decide) (ps := [30]) (ws := [5]) (bound_coin 5 5 (by decide) (ps := []) (ws := []) bound_nil))))

private theorem tail19 : bounded (diffs [30,42,24,20] (zterm [4,3,6,8])) 116 := by
  rw [diffs_perm (ps := [30,42,24,20]) (qs := [20,30,42,24]) (by decide)]
  exact bound_term _ _ _ (bound_coin 4 4 (by decide) (ps := [30,42,24]) (ws := [3,6,8]) (bound_coin 3 9 (by decide) (ps := [42,24]) (ws := [6,8]) (bound_coin 6 6 (by decide) (ps := [24]) (ws := [8]) (bound_coin 8 2 (by decide) (ps := []) (ws := []) bound_nil))))

private def ztotal (n : ℤ) := zterm [8,4,2,1] n + zterm [7,4,2,8] n + zterm [6,4,8,1] n + zterm [6,4,7,8] n + zterm [5,4,7,6] n + zterm [6,4,7] n + zterm [10,3,2,4] n + zterm [8,3,10,4] n + zterm [7,10,2,4] n + zterm [7,8,10,4] n + zterm [5,8,7,4] n + zterm [7,8,4] n + zterm [6,10,7,5] n + zterm [6,10,2,7] n + zterm [6,8,10,5] n + zterm [6,10,5] n + zterm [6,3,10,8] n + zterm [6,3,2,10] n + zterm [4,8,6,5] n + zterm [4,3,6,8] n

private theorem ztotal_nat (n : ℕ) : ztotal n = total n := by
  simp only [ztotal, total, zterm_nat, Nat.cast_add]

private theorem ztotal_tail : bounded (diffs [30,42,24,20] ztotal) 116 := by
  intro n hn
  unfold ztotal
  simp only [diffs_add]
  rw [tail0 n hn, tail1 n hn, tail2 n hn, tail3 n hn, tail4 n hn, tail5 n hn, tail6 n hn, tail7 n hn, tail8 n hn, tail9 n hn, tail10 n hn, tail11 n hn, tail12 n hn, tail13 n hn, tail14 n hn, tail15 n hn, tail16 n hn, tail17 n hn, tail18 n hn, tail19 n hn]
  rfl

private def delta (t n : ℤ) := ztotal (n+t) - ztotal n

private theorem delta_tail (t : ℤ) (ht : -1 ≤ t) (m : ℕ) (hm : 60 ≤ m) :
    0 ≤ diffs [30,42,24,20] (delta t) (2*m) := by
  unfold delta
  rw [diffs_sub, diffs_shift]
  dsimp only
  rw [ztotal_tail _ (by omega), ztotal_tail _ (by omega)]
  decide

private theorem lift_pos (k : ℕ) (hk : 0 < k) (hk' : k ≤ 60) (f : ℤ → ℤ)
    (small : ∀ i : Fin 60, 0 ≤ f (2*(i.val : ℤ)))
    (large : ∀ m : ℕ, 60 ≤ m → 0 ≤ diff (2*k) f (2*m)) (m : ℕ) :
    0 ≤ f (2*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 60
    · exact small ⟨m,h⟩
    · have hs := ih (m-k) (by omega)
      have hl := large m (by omega)
      dsimp only [diff] at hl
      have he : 2*(m : ℤ) - (2*k : ℕ) = 2*((m-k : ℕ) : ℤ) := by omega
      rw [he] at hl
      omega


/- Finite base cases. Each 16-bit digit is one coefficient, with the
constant coefficient in the low digit. The recurrence checks every digit. -/
private def digit (code n : ℕ) : ℕ := (code >>> (16*n)) % 65536

private def agrees (ws : List ℕ) (code : ℕ) := ∀ n : ℕ, n < 120 → ways ws n = digit code n

private theorem check_row (w : ℕ) (hw : 0 < w) (ws : List ℕ) (a b : ℕ) (ha : agrees ws a)
    (hb : ∀ i : Fin 120, digit b i = digit a i + if w ≤ i.val then digit b (i-w) else 0) :
    agrees (w::ws) b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h := hb ⟨n,hn⟩
    change digit b n = digit a n + (if w ≤ n then digit b (n-w) else 0) at h
    change addCoin w (ways ws) n = _
    rw [addCoin.eq_def, ha n hn]
    by_cases hle : w ≤ n
    · rw [if_pos ⟨hw,hle⟩]
      change digit a n + ways (w::ws) (n-w) = _
      rw [ih _ (by omega) (by omega)]
      simpa [hle] using h.symm
    · simpa [hle] using h.symm

private theorem rowBase : agrees [] 1 := by
  intro n hn
  have h : ∀ i : Fin 120, (if i.val = 0 then 1 else 0) = digit 1 i := by decide +kernel
  exact h ⟨n,hn⟩

private def row1Code : ℕ := 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
private theorem row1 : agrees [1] row1Code :=
  check_row 1 (by decide) _ _ _ rowBase (by decide +kernel)

private def row4Code : ℕ := 0x100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
private theorem row4 : agrees [4] row4Code :=
  check_row 4 (by decide) _ _ _ rowBase (by decide +kernel)

private def row5Code : ℕ := 0x10000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000000001
private theorem row5 : agrees [5] row5Code :=
  check_row 5 (by decide) _ _ _ rowBase (by decide +kernel)

private def row6Code : ℕ := 0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001
private theorem row6 : agrees [6] row6Code :=
  check_row 6 (by decide) _ _ _ rowBase (by decide +kernel)

private def row7Code : ℕ := 0x100000000000000000000000000010000000000000000000000000001000000000000000000000000000100000000000000000000000000010000000000000000000000000001000000000000000000000000000100000000000000000000000000010000000000000000000000000001000000000000000000000000000100000000000000000000000000010000000000000000000000000001000000000000000000000000000100000000000000000000000000010000000000000000000000000001000000000000000000000000000100000000000000000000000000010000000000000000000000000001
private theorem row7 : agrees [7] row7Code :=
  check_row 7 (by decide) _ _ _ rowBase (by decide +kernel)

private def row8Code : ℕ := 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
private theorem row8 : agrees [8] row8Code :=
  check_row 8 (by decide) _ _ _ rowBase (by decide +kernel)

private def row10Code : ℕ := 0x100000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000001
private theorem row10 : agrees [10] row10Code :=
  check_row 10 (by decide) _ _ _ rowBase (by decide +kernel)

private def row2_1Code : ℕ := 0x3c003c003b003b003a003a00390039003800380037003700360036003500350034003400330033003200320031003100300030002f002f002e002e002d002d002c002c002b002b002a002a00290029002800280027002700260026002500250024002400230023002200220021002100200020001f001f001e001e001d001d001c001c001b001b001a001a00190019001800180017001700160016001500150014001400130013001200120011001100100010000f000f000e000e000d000d000c000c000b000b000a000a000900090008000800070007000600060005000500040004000300030002000200010001
private theorem row2_1 : agrees [2,1] row2_1Code :=
  check_row 2 (by decide) _ _ _ row1 (by decide +kernel)

private def row2_4Code : ℕ := 0x1e0000001e0000001d0000001d0000001c0000001c0000001b0000001b0000001a0000001a00000019000000190000001800000018000000170000001700000016000000160000001500000015000000140000001400000013000000130000001200000012000000110000001100000010000000100000000f0000000f0000000e0000000e0000000d0000000d0000000c0000000c0000000b0000000b0000000a0000000a000000090000000900000008000000080000000700000007000000060000000600000005000000050000000400000004000000030000000300000002000000020000000100000001
private theorem row2_4 : agrees [2,4] row2_4Code :=
  check_row 2 (by decide) _ _ _ row4 (by decide +kernel)

private def row2_7Code : ℕ := 0x900090008000900080009000800090008000800080008000800080008000800070008000700080007000800070007000700070007000700070007000600070006000700060007000600060006000600060006000600060005000600050006000500060005000500050005000500050005000500040005000400050004000500040004000400040004000400040004000300040003000400030004000300030003000300030003000300030002000300020003000200030002000200020002000200020002000200010002000100020001000200010001000100010001000100010001000000010000000100000001
private theorem row2_7 : agrees [2,7] row2_7Code :=
  check_row 2 (by decide) _ _ _ row7 (by decide +kernel)

private def row2_8Code : ℕ := 0xf0000000f0000000f0000000f0000000e0000000e0000000e0000000e0000000d0000000d0000000d0000000d0000000c0000000c0000000c0000000c0000000b0000000b0000000b0000000b0000000a0000000a0000000a0000000a000000090000000900000009000000090000000800000008000000080000000800000007000000070000000700000007000000060000000600000006000000060000000500000005000000050000000500000004000000040000000400000004000000030000000300000003000000030000000200000002000000020000000200000001000000010000000100000001
private theorem row2_8 : agrees [2,8] row2_8Code :=
  check_row 2 (by decide) _ _ _ row8 (by decide +kernel)

private def row2_10Code : ℕ := 0xc0000000c0000000c0000000c0000000c0000000b0000000b0000000b0000000b0000000b0000000a0000000a0000000a0000000a0000000a000000090000000900000009000000090000000900000008000000080000000800000008000000080000000700000007000000070000000700000007000000060000000600000006000000060000000600000005000000050000000500000005000000050000000400000004000000040000000400000004000000030000000300000003000000030000000300000002000000020000000200000002000000020000000100000001000000010000000100000001
private theorem row2_10 : agrees [2,10] row2_10Code :=
  check_row 2 (by decide) _ _ _ row10 (by decide +kernel)

private def row4_7Code : ℕ := 0x500040004000500040004000400050004000400040004000400040004000400040004000300040004000400030004000400030003000400040003000300040003000300030004000300030003000300030003000300030003000300020003000300030002000300030002000200030003000200020003000200020002000300020002000200020002000200020002000200020001000200020002000100020002000100010002000200010001000200010001000100020001000100010001000100010001000100010001000000010001000100000001000100000000000100010000000000010000000000000001
private theorem row4_7 : agrees [4,7] row4_7Code :=
  check_row 4 (by decide) _ _ _ row7 (by decide +kernel)

private def row6_5Code : ℕ := 0x400040004000400040004000400040004000400030004000400040004000300030004000400040003000300030004000400030003000300030004000300030003000300030003000300030003000300020003000300030003000200020003000300030002000200020003000300020002000200020003000200020002000200020002000200020002000200010002000200020002000100010002000200020001000100010002000200010001000100010002000100010001000100010001000100010001000100000001000100010001000000000001000100010000000000000001000100000000000000000001
private theorem row6_5 : agrees [6,5] row6_5Code :=
  check_row 6 (by decide) _ _ _ row5 (by decide +kernel)

private def row6_8Code : ℕ := 0x50000000500000005000000050000000500000005000000040000000500000005000000040000000400000005000000040000000400000004000000040000000400000004000000030000000400000004000000030000000300000004000000030000000300000003000000030000000300000003000000020000000300000003000000020000000200000003000000020000000200000002000000020000000200000002000000010000000200000002000000010000000100000002000000010000000100000001000000010000000100000001000000000000000100000001000000000000000000000001
private theorem row6_8 : agrees [6,8] row6_8Code :=
  check_row 6 (by decide) _ _ _ row8 (by decide +kernel)

private def row7_4Code : ℕ := 0x500040004000500040004000400050004000400040004000400040004000400040004000300040004000400030004000400030003000400040003000300040003000300030004000300030003000300030003000300030003000300020003000300030002000300030002000200030003000200020003000200020002000300020002000200020002000200020002000200020001000200020002000100020002000100010002000200010001000200010001000100020001000100010001000100010001000100010001000000010001000100000001000100000000000100010000000000010000000000000001
private theorem row7_4 : agrees [7,4] row7_4Code :=
  check_row 7 (by decide) _ _ _ row4 (by decide +kernel)

private def row7_5Code : ℕ := 0x400030004000300040003000300040003000400030003000300030004000300030003000300030003000300030003000300030002000300030003000300020003000200030003000200030002000300020002000300020003000200020002000200030002000200020002000200020002000200020002000200010002000200020002000100020001000200020001000200010002000100010002000100020001000100010001000200010001000100010001000100010001000100010001000000010001000100010000000100000001000100000001000000010000000000010000000100000000000000000001
private theorem row7_5 : agrees [7,5] row7_5Code :=
  check_row 7 (by decide) _ _ _ row5 (by decide +kernel)

private def row7_6Code : ℕ := 0x300030003000300030003000200030003000300030003000200020003000300030003000200020002000300030003000200020002000200030003000200020002000200020003000200020002000200020002000200020002000200020002000100020002000200020002000100010002000200020002000100010001000200020002000100010001000100020002000100010001000100010002000100010001000100010001000100010001000100010001000000010001000100010001000000000001000100010001000000000000000100010001000000000000000000010001000000000000000000000001
private theorem row7_6 : agrees [7,6] row7_6Code :=
  check_row 7 (by decide) _ _ _ row6 (by decide +kernel)

private def row7_8Code : ℕ := 0x300020002000200020002000200030002000200020002000200020002000200020002000200020002000200010002000200020002000200020001000100020002000200020002000100010001000200020002000200010001000100010002000200020001000100010001000100020002000100010001000100010001000200010001000100010001000100010001000100010001000100010001000000010001000100010001000100000000000100010001000100010000000000000001000100010001000000000000000000010001000100000000000000000000000100010000000000000000000000000001
private theorem row7_8 : agrees [7,8] row7_8Code :=
  check_row 7 (by decide) _ _ _ row8 (by decide +kernel)

private def row8_1Code : ℕ := 0xf000f000f000f000f000f000f000f000e000e000e000e000e000e000e000e000d000d000d000d000d000d000d000d000c000c000c000c000c000c000c000c000b000b000b000b000b000b000b000b000a000a000a000a000a000a000a000a000900090009000900090009000900090008000800080008000800080008000800070007000700070007000700070007000600060006000600060006000600060005000500050005000500050005000500040004000400040004000400040004000300030003000300030003000300030002000200020002000200020002000200010001000100010001000100010001
private theorem row8_1 : agrees [8,1] row8_1Code :=
  check_row 8 (by decide) _ _ _ row1 (by decide +kernel)

private def row8_4Code : ℕ := 0xf000000000000000f000000000000000e000000000000000e000000000000000d000000000000000d000000000000000c000000000000000c000000000000000b000000000000000b000000000000000a000000000000000a000000000000000900000000000000090000000000000008000000000000000800000000000000070000000000000007000000000000000600000000000000060000000000000005000000000000000500000000000000040000000000000004000000000000000300000000000000030000000000000002000000000000000200000000000000010000000000000001
private theorem row8_4 : agrees [8,4] row8_4Code :=
  check_row 8 (by decide) _ _ _ row4 (by decide +kernel)

private def row10_4Code : ℕ := 0x60000000600000006000000060000000600000006000000050000000600000005000000060000000500000005000000050000000500000005000000050000000400000005000000040000000500000004000000040000000400000004000000040000000400000003000000040000000300000004000000030000000300000003000000030000000300000003000000020000000300000002000000030000000200000002000000020000000200000002000000020000000100000002000000010000000200000001000000010000000100000001000000010000000100000000000000010000000000000001
private theorem row10_4 : agrees [10,4] row10_4Code :=
  check_row 10 (by decide) _ _ _ row4 (by decide +kernel)

private def row10_5Code : ℕ := 0xc0000000000000000000c0000000000000000000b0000000000000000000b0000000000000000000a0000000000000000000a000000000000000000090000000000000000000900000000000000000008000000000000000000080000000000000000000700000000000000000007000000000000000000060000000000000000000600000000000000000005000000000000000000050000000000000000000400000000000000000004000000000000000000030000000000000000000300000000000000000002000000000000000000020000000000000000000100000000000000000001
private theorem row10_5 : agrees [10,5] row10_5Code :=
  check_row 10 (by decide) _ _ _ row5 (by decide +kernel)

private def row10_8Code : ℕ := 0x30000000300000003000000030000000300000003000000030000000300000002000000030000000300000003000000020000000200000003000000030000000200000002000000020000000300000002000000020000000200000002000000020000000200000002000000020000000100000002000000020000000200000001000000010000000200000002000000010000000100000001000000020000000100000001000000010000000100000001000000010000000100000001000000000000000100000001000000010000000000000000000000010000000100000000000000000000000000000001
private theorem row10_8 : agrees [10,8] row10_8Code :=
  check_row 10 (by decide) _ _ _ row8 (by decide +kernel)

private def row3_2_4Code : ℕ := 0x1360140012c01360122012c01180122010f01180105010f00fc010500f300fc00ea00f300e100ea00d900e100d000d900c800d000c000c800b800c000b000b800a900b000a100a9009a00a10093009a008c00930085008c007f00850078007f00720078006c00720066006c00600066005b00600055005b00500055004b00500046004b00410046003d00410038003d0034003800300034002c00300028002c0025002800210025001e0021001b001e0018001b001500180013001500100013000e0010000c000e000a000c0008000a0007000800050007000400050003000400020003000100020001000100000001
private theorem row3_2_4 : agrees [3,2,4] row3_2_4Code :=
  check_row 3 (by decide) _ _ _ row2_4 (by decide +kernel)

private def row3_2_10Code : ℕ := 0x820086007e0082007a007e0076007a00720076006e0072006a006e0067006a00630067005f0063005c005f0058005c0055005800520055004e0052004b004e0048004b0045004800420045003f0042003c003f0039003c003700390034003700310034002f0031002c002f002a002c0028002a002500280023002500210023001f0021001d001f001b001d0019001b0017001900160017001400160012001400110012000f0011000e000f000d000e000b000d000a000b0009000a00080009000700080006000700050006000400050004000400030004000200030002000200010002000100010001000100000001
private theorem row3_2_10 : agrees [3,2,10] row3_2_10Code :=
  check_row 3 (by decide) _ _ _ row2_10 (by decide +kernel)

private def row3_6_8Code : ℕ := 0x370032003c0037002d003c0032002d0037003200280037002d00280032002d0024003200280024002d00280020002d0024002000280024001c00280020001c0024002000180024001c00180020001c0015002000180015001c00180012001c0015001200180015000f00180012000f00150012000c0015000f000c0012000f000a0012000c000a000f000c0008000f000a0008000c000a0006000c00080006000a00080004000a000600040008000600030008000400030006000400020006000300020004000300010004000200010003000200000003000100000002000100000002000000000001000000000001
private theorem row3_6_8 : agrees [3,6,8] row3_6_8Code :=
  check_row 3 (by decide) _ _ _ row6_8 (by decide +kernel)

private def row3_10_4Code : ℕ := 0x42004400400042003e0040003c003e003a003c0038003a00360038003400360033003400300033002f0030002d002f002b002d002a002b0028002a0026002800250026002300250022002300200022001f0020001d001f001c001d001b001c0019001b0018001900170018001500170015001500130015001200130011001200100011000f0010000e000f000d000e000c000d000b000c000b000b0009000b0009000900080009000700080007000700060007000500060005000500040005000400040003000400030003000200030002000200020002000100020001000100010001000000010001000000000001
private theorem row3_10_4 : agrees [3,10,4] row3_10_4Code :=
  check_row 3 (by decide) _ _ _ row10_4 (by decide +kernel)

private def row3_10_8Code : ℕ := 0x2200230021002200200021001f0020001e001f001d001e001c001d001b001c001a001b0019001a0019001900170019001600170016001600150016001400150013001400120013001200120011001200100011000f0010000f000f000e000f000d000e000d000d000c000d000b000c000b000b000a000b000a000a0009000a00080009000800080008000800070008000600070006000600060006000500060005000500040005000400040004000400030004000300030003000300020003000200020002000200020002000100020001000100010001000100010001000100000001000000000001000000000001
private theorem row3_10_8 : agrees [3,10,8] row3_10_8Code :=
  check_row 3 (by decide) _ _ _ row10_8 (by decide +kernel)

private def row4_2_1Code : ℕ := 0x3a203a2038403840366036603490349032c032c0310031002f402f402d902d902be02be02a402a4028a028a027102710258025802400240022802280211021101fa01fa01e401e401ce01ce01b901b901a401a401900190017c017c0169016901560156014401440132013201210121011001100100010000f000f000e100e100d200d200c400c400b600b600a900a9009c009c009000900084008400790079006e006e00640064005a005a0051005100480048004000400038003800310031002a002a00240024001e001e001900190014001400100010000c000c0009000900060006000400040002000200010001
private theorem row4_2_1 : agrees [4,2,1] row4_2_1Code :=
  check_row 4 (by decide) _ _ _ row2_1 (by decide +kernel)

private def row4_2_8Code : ℕ := 0xf0000000f0000000e1000000e1000000d2000000d2000000c4000000c4000000b6000000b6000000a9000000a90000009c0000009c0000009000000090000000840000008400000079000000790000006e0000006e00000064000000640000005a0000005a000000510000005100000048000000480000004000000040000000380000003800000031000000310000002a0000002a00000024000000240000001e0000001e0000001900000019000000140000001400000010000000100000000c0000000c00000009000000090000000600000006000000040000000400000002000000020000000100000001
private theorem row4_2_8 : agrees [4,2,8] row4_2_8Code :=
  check_row 4 (by decide) _ _ _ row2_8 (by decide +kernel)

private def row4_7_6Code : ℕ := 0x2e0032002c0031002b002f0029002e0028002c0027002b0025002900240028002300270021002500200024001f0023001e0021001c0020001c001f001a001e0019001c0018001c0017001a0016001900150018001400170013001600120015001100140010001300100012000e0011000e0010000d0010000c000e000b000e000b000d000a000c0009000b0009000b0008000a0007000900070009000600080006000700050007000500060004000600040005000300050003000400030004000200030002000300020003000100020001000200010002000100010000000100010001000000010000000000000001
private theorem row4_7_6 : agrees [4,7,6] row4_7_6Code :=
  check_row 4 (by decide) _ _ _ row7_6 (by decide +kernel)

private def row4_7_8Code : ℕ := 0x270022001e002900240020001c00270022001e001a00240020001c00180022001e001a00160020001c00180014001e001a00160013001c001800140011001a001600130010001800140011000e001600130010000d00140011000e000b00130010000d000a0011000e000b00090010000d000a0008000e000b00090007000d000a00080006000b000900070005000a000800060004000900070005000300080006000400030007000500030002000600040003000200050003000200010004000300020001000300020001000000030002000100000002000100000000000200010000000000010000000000000001
private theorem row4_7_8 : agrees [4,7,8] row4_7_8Code :=
  check_row 4 (by decide) _ _ _ row7_8 (by decide +kernel)

private def row4_8_1Code : ℕ := 0xf000f000f000f000e100e100e100e100d200d200d200d200c400c400c400c400b600b600b600b600a900a900a900a9009c009c009c009c009000900090009000840084008400840079007900790079006e006e006e006e0064006400640064005a005a005a005a00510051005100510048004800480048004000400040004000380038003800380031003100310031002a002a002a002a0024002400240024001e001e001e001e001900190019001900140014001400140010001000100010000c000c000c000c00090009000900090006000600060006000400040004000400020002000200020001000100010001
private theorem row4_8_1 : agrees [4,8,1] row4_8_1Code :=
  check_row 4 (by decide) _ _ _ row8_1 (by decide +kernel)

private def row6_4_7Code : ℕ := 0x2e0032002c0031002b002f0029002e0028002c0027002b0025002900240028002300270021002500200024001f0023001e0021001c0020001c001f001a001e0019001c0018001c0017001a0016001900150018001400170013001600120015001100140010001300100012000e0011000e0010000d0010000c000e000b000e000b000d000a000c0009000b0009000b0008000a0007000900070009000600080006000700050007000500060004000600040005000300050003000400030004000200030002000300020003000100020001000200010002000100010000000100010001000000010000000000000001
private theorem row6_4_7 : agrees [6,4,7] row6_4_7Code :=
  check_row 6 (by decide) _ _ _ row4_7 (by decide +kernel)

private def row6_10_5Code : ℕ := 0x16001a001a001e001e00160016001a001a001e001200160016001a001a0012001200160016001a000f0012001200160016000f000f001200120016000c000f000f00120012000c000c000f000f00120009000c000c000f000f00090009000c000c000f000700090009000c000c0007000700090009000c000500070007000900090005000500070007000900030005000500070007000300030005000500070002000300030005000500020002000300030005000100020002000300030001000100020002000300000001000100020002000000000001000100020000000000000001000100000000000000000001
private theorem row6_10_5 : agrees [6,10,5] row6_10_5Code :=
  check_row 6 (by decide) _ _ _ row10_5 (by decide +kernel)

private def row7_8_4Code : ℕ := 0x270022001e002900240020001c00270022001e001a00240020001c00180022001e001a00160020001c00180014001e001a00160013001c001800140011001a001600130010001800140011000e001600130010000d00140011000e000b00130010000d000a0011000e000b00090010000d000a0008000e000b00090007000d000a00080006000b000900070005000a000800060004000900070005000300080006000400030007000500030002000600040003000200050003000200010004000300020001000300020001000000030002000100000002000100000000000200010000000000010000000000000001
private theorem row7_8_4 : agrees [7,8,4] row7_8_4Code :=
  check_row 7 (by decide) _ _ _ row8_4 (by decide +kernel)

private def row8_6_5Code : ℕ := 0x21002300200022001f0021001e0020001d001f001c001e001b001d001a001c0019001b0019001a00170019001600190016001700150016001400160013001500120014001200130011001200100012000f0011000f0010000e000f000d000f000d000e000c000d000b000d000b000c000a000b000a000b0009000a0008000a00080009000800080007000800060008000600070006000600050006000500060004000500040005000400040003000400030004000300030002000300020003000200020002000200010002000100020001000100010001000100010000000100000001000100000000000000000001
private theorem row8_6_5 : agrees [8,6,5] row8_6_5Code :=
  check_row 8 (by decide) _ _ _ row6_5 (by decide +kernel)

private def row8_7_4Code : ℕ := 0x270022001e002900240020001c00270022001e001a00240020001c00180022001e001a00160020001c00180014001e001a00160013001c001800140011001a001600130010001800140011000e001600130010000d00140011000e000b00130010000d000a0011000e000b00090010000d000a0008000e000b00090007000d000a00080006000b000900070005000a000800060004000900070005000300080006000400030007000500030002000600040003000200050003000200010004000300020001000300020001000000030002000100000002000100000000000200010000000000010000000000000001
private theorem row8_7_4 : agrees [8,7,4] row8_7_4Code :=
  check_row 8 (by decide) _ _ _ row7_4 (by decide +kernel)

private def row8_10_4Code : ℕ := 0x30000000360000002d000000330000002a00000030000000270000002d000000240000002a00000022000000270000001f000000240000001d000000220000001a0000001f000000180000001d000000160000001a0000001400000018000000120000001600000010000000140000000e000000120000000d000000100000000b0000000e0000000a0000000d000000080000000b000000070000000a0000000600000008000000050000000700000004000000060000000300000005000000020000000400000002000000030000000100000002000000010000000200000000000000010000000000000001
private theorem row8_10_4 : agrees [8,10,4] row8_10_4Code :=
  check_row 8 (by decide) _ _ _ row10_4 (by decide +kernel)

private def row8_10_5Code : ℕ := 0x120018000f0015001800120015000f00120018000f0015000c00120015000f0012000c000f0015000c0012000a000f0012000c000f000a000c0012000a000f0008000c000f000a000c0008000a000f0008000c0006000a000c0008000a00060008000c0006000a00040008000a0006000800040006000a000400080003000600080004000600030004000800030006000200040006000300040002000300060002000400010003000400020003000100020004000100030000000200030001000200000001000300000002000000010002000000010000000000020000000100000000000100000000000000000001
private theorem row8_10_5 : agrees [8,10,5] row8_10_5Code :=
  check_row 8 (by decide) _ _ _ row10_5 (by decide +kernel)

private def row10_2_4Code : ℕ := 0xc6000000c0000000ba000000b4000000ae000000a8000000a20000009d00000097000000920000008c00000087000000820000007d00000078000000730000006e0000006a00000065000000610000005c0000005800000054000000500000004c0000004800000044000000410000003d0000003a0000003600000033000000300000002d0000002a0000002700000024000000220000001f0000001d0000001a00000018000000160000001400000012000000100000000e0000000d0000000b0000000a00000008000000070000000600000005000000040000000300000002000000020000000100000001
private theorem row10_2_4 : agrees [10,2,4] row10_2_4Code :=
  check_row 10 (by decide) _ _ _ row2_4 (by decide +kernel)

private def row10_2_7Code : ℕ := 0x38003d0036003b0034003a0032003800310036002f0034002e0032002c0031002a002f0029002e0027002c0026002a00240029002300270022002600200024001f0023001d0022001c0020001b001f001a001d0019001c0017001b0016001a001500190014001700130016001200150011001400100013000f0012000e0011000d0010000c000f000c000e000b000d000a000c0009000c0008000b0008000a0007000900070008000600080005000700050007000400060004000500030005000300040003000400020003000200030001000300010002000100020001000100010001000000010000000100000001
private theorem row10_2_7 : agrees [10,2,7] row10_2_7Code :=
  check_row 10 (by decide) _ _ _ row2_7 (by decide +kernel)

private def row10_7_5Code : ℕ := 0x180013001a0014001c0016001100180013001a001400100016001100180013000e0014001000160011000d0013000e00140010000b0011000d0013000e000a0010000b0011000d0009000e000a0010000b0008000d0009000e000a0007000b0008000d00090006000a0007000b0008000500090006000a000700040008000500090006000300070004000800050003000600030007000400020005000300060003000200040002000500030001000300020004000200010003000100030002000000020001000300010000000200000002000100000001000000020000000000010000000100000000000000000001
private theorem row10_7_5 : agrees [10,7,5] row10_7_5Code :=
  check_row 10 (by decide) _ _ _ row7_5 (by decide +kernel)

private def row4_3_6_8Code : ℕ := 0x25d02760244025d022602440208022601f9020801d601f901c201d601ae01c2019501ae017c01950171017c01540171014401540134014401200134010c01200104010c00ec010400e000ec00d400e000c400d400b400c400af00b4009c00af0093009c008a0093007e008a0072007e006f00720060006f005a00600054005a004b00540042004b004100420036004100320036002e00320028002e0022002800220022001a00220018001a0016001800120016000e0012000f000e000a000f0009000a0008000900060008000400060005000400020005000200020002000200010002000000010001000000000001
private theorem row4_3_6_8 : agrees [4,3,6,8] row4_3_6_8Code :=
  check_row 4 (by decide) _ _ _ row3_6_8 (by decide +kernel)

private def row4_8_6_5Code : ℕ := 0x169018c015c017e01480169013c015c01290148011e013c010c01290102011e00f1010c00e8010200d800f100cf00e800c100d800b900cf00ab00c100a400b9009700ab009100a400850097007f009100740085006f007f006500740060006f0057006500530060004a005700470053003f004a003c00470035003f0032003c002c0035002a00320024002c0022002a001d0024001c00220017001d0016001c0012001700110016000e0012000d0011000a000e000a000d0007000a0007000a000500070005000700030005000300050002000300020003000100020001000200000001000100010000000000000001
private theorem row4_8_6_5 : agrees [4,8,6,5] row4_8_6_5Code :=
  check_row 4 (by decide) _ _ _ row8_6_5 (by decide +kernel)

private def row5_4_7_6Code : ℕ := 0x1b201aa019e0197018b018401780172016601600155014f0144013e0134012e0124011f011501100106010100f800f400eb00e600dd00d900d100cd00c500c100b900b500ae00ab00a300a000990096008f008c00860083007d007a00740072006c006a00640062005d005b00560054004f004d0049004800430041003d003c0038003700330032002e002d002a00290026002500220021001e001e001b001b00180017001500150013001200100010000e000e000c000c000a000a00090009000700070006000600050005000400040003000300020003000200020001000100010001000100010000000000000001
private theorem row5_4_7_6 : agrees [5,4,7,6] row5_4_7_6Code :=
  check_row 5 (by decide) _ _ _ row4_7_6 (by decide +kernel)

private def row5_8_7_4Code : ℕ := 0x14d0143013e013c012f0126012101200113010b0106010500f900f100ed00ec00e100d900d500d500ca00c300bf00bf00b500ae00ab00ab00a1009b00980098008f008900870087007e007900760077006f006a006800680061005c005a005b00540050004e004f0048004400430044003e003a0039003a0034003100300031002c0029002800290024002200210022001e001b001b001c00180016001500170013001100110012000f000d000d000e000b000a000a000b0008000700070008000600050005000600040003000300040003000200020003000100010001000200010000000100010000000000000001
private theorem row5_8_7_4 : agrees [5,8,7,4] row5_8_7_4Code :=
  check_row 5 (by decide) _ _ _ row8_7_4 (by decide +kernel)

private def row6_3_2_10Code : ℕ := 0x3c603f403a003c6036e03a00344036e0322034402f4032202ce02f402b002ce028602b00264028602490264022302490205022301ed020501cb01ed01b001cb019b01b0017d019b0165017d0153016501380153012301380114012300fc011400ea00fc00dd00ea00c800dd00b900c800ae00b9009c00ae008f009c0086008f00770086006c00770065006c00580065004f0058004a004f003f004a0038003f00340038002b00340026002b00230026001c00230018001c0016001800110016000e0011000d000e0009000d000700090007000700040007000300040003000300010003000100010001000100000001
private theorem row6_3_2_10 : agrees [6,3,2,10] row6_3_2_10Code :=
  check_row 6 (by decide) _ _ _ row3_2_10 (by decide +kernel)

private def row6_3_10_8Code : ℕ := 0x101010d00fc010100ea00fc00df00ea00db00df00ca00db00c000ca00bd00c000ad00bd00a400ad00a200a4009300a2008b00930089008b007c00890075007c0073007500670073006100670060006100550060004f0055004f004f0045004f0040004500400040003700400033003700330033002b00330028002b0028002800210028001e0021001f001e0019001f0016001900170016001200170010001200110010000c0011000b000c000c000b0008000c000700080008000700050008000400050005000400030005000200030003000200010003000100010002000100000002000000000001000000000001
private theorem row6_3_10_8 : agrees [6,3,10,8] row6_3_10_8Code :=
  check_row 6 (by decide) _ _ _ row3_10_8 (by decide +kernel)

private def row6_4_7_8Code : ℕ := 0x105012700f5011e00ed010d00de010500d700f500c900ed00c200de00b500d700af00c900a200c2009d00b5009100af008c00a20081009d007d00910072008c006e00810065007d006100720058006e00550065004d0061004a0058004200550040004d0039004a0037004200300040002f003900290037002700300022002f00210029001c0027001b0022001700210016001c0012001b00120017000e0016000e0012000b0012000b000e0008000e0008000b0006000b0006000800040008000400060003000600030004000100040002000300010003000100010000000200010001000000010000000000000001
private theorem row6_4_7_8 : agrees [6,4,7,8] row6_4_7_8Code :=
  check_row 6 (by decide) _ _ _ row4_7_8 (by decide +kernel)

private def row6_4_8_1Code : ℕ := 0x717071706c706c7067206720627062705d705d705910591054605460505050504bf04bf04820482044104410409040903cc03cc03980398036003600330033002fc02fc02d002d002a002a002780278024c024c0227022701ff01ff01de01de01b901b9019b019b017a017a015f015f0141014101290129010e010e00f900f900e100e100ce00ce00b900b900a900a9009600960088008800780078006c006c005e005e00540054004800480040004000360036002f002f0027002700220022001b001b0017001700120012000f000f000b000b00090009000600060005000500030003000200020001000100010001
private theorem row6_4_8_1 : agrees [6,4,8,1] row6_4_8_1Code :=
  check_row 6 (by decide) _ _ _ row4_8_1 (by decide +kernel)

private def row6_8_10_5Code : ℕ := 0x9900aa009200a50090009900870092008300900078008700720083007100780069007200660071005c0069005700660057005c00500057004d0057004500500041004d00410045003b0041003900410032003b002f0039002f0032002a002f0029002f0023002a0020002900210023001d0020001c00210017001d0015001c001600170013001500120016000e0013000d0012000e000e000b000d000b000e0008000b0007000b000800080006000700060008000400060003000600040004000300030003000400010003000100030002000100010001000100020000000100000001000100000000000000000001
private theorem row6_8_10_5 : agrees [6,8,10,5] row6_8_10_5Code :=
  check_row 6 (by decide) _ _ _ row8_10_5 (by decide +kernel)

private def row6_10_2_7Code : ℕ := 0x19e01db018b01c6017801b20166019e0155018b014401780134016601240155011501440106013400f8012400eb011500dd010600d100f800c500eb00b900dd00ae00d100a300c5009900b9008f00ae008600a3007d00990074008f006c00860064007d005d00740056006c004f00640049005d00430056003d004f0038004900330043002e003d002a0038002600330022002e001e002a001b0026001800220015001e0013001b00100018000e0015000c0013000a00100009000e0007000c0006000a0005000900040007000300060002000500020004000100030001000200010002000000010000000100000001
private theorem row6_10_2_7 : agrees [6,10,2,7] row6_10_2_7Code :=
  check_row 6 (by decide) _ _ _ row10_2_7 (by decide +kernel)

private def row6_10_7_5Code : ℕ := 0xb700b400b400ae00ac00a4009f00a1009a009a0090008e008e008900870080007c007e00780078006f006d006e006a00680062005e0060005b005c005400520053004f004e00490046004800430044003d003c003d003a003900340032003400300031002b002a002b0029002800240022002400210022001d001c001d001b001b0018001600180015001600120012001300110011000e000d000f000d000e000a000a000b000a000a00080007000800070008000500050006000500050004000300040003000400020002000300020002000100010002000100020000000000010001000100000000000000000001
private theorem row6_10_7_5 : agrees [6,10,7,5] row6_10_7_5Code :=
  check_row 6 (by decide) _ _ _ row10_7_5 (by decide +kernel)

private def row7_4_2_8Code : ℕ := 0x2e7035202c0033002a20307027e02e7026202c0024002a20226027e0206026201ee024001d0022601ba0206019e01ee018a01d0017001ba015d019e0145018a01340170011e015d010e014500fa013400ec011e00d9010e00cc00fa00bb00ec00b000d900a000cc009600bb008800b0007f00a000720096006a0088005f007f00580072004e006a0048005f003f0058003a004e00320048002e003f0027003a00240032001e002e001b0027001600240014001e0010001b000e0016000b0014000a00100007000e0006000b0004000a0004000700020006000200040001000400010002000000020000000100000001
private theorem row7_4_2_8 : agrees [7,4,2,8] row7_4_2_8Code :=
  check_row 7 (by decide) _ _ _ row4_2_8 (by decide +kernel)

private def row7_8_10_4Code : ℕ := 0xa500b8009900b4009600a8008b00a500880099007e0096007b008b00720088006f007e0066007b00640072005b006f005a0066005100640050005b0048005a0047005100400050003e004800380047003700400031003e00300038002a0037002a0031002400300024002a001f002a001f0024001a0024001a001f0016001f0016001a0012001a00120016000f0016000f0012000c0012000c000f0009000f000a000c0007000c000800090005000a00060007000400080004000500030006000300040002000400020003000100030002000200000002000100010000000200010000000000010000000000000001
private theorem row7_8_10_4 : agrees [7,8,10,4] row7_8_10_4Code :=
  check_row 7 (by decide) _ _ _ row8_10_4 (by decide +kernel)

private def row7_10_2_4Code : ℕ := 0x25f02b90242029a0227027c020c025f01f3024201da022701c2020c01ab01f3019401da017f01c2016a01ab015601940143017f0130016a011f0156010d014300fd013000ed011f00de010d00d000fd00c200ed00b500de00a800d0009c00c2009100b5008600a8007c009c00720091006900860060007c00580072005000690049006000420058003c00500036004900300042002b003c0026003600220030001e002b001a0026001700220013001e0011001a000e0017000c0013000a00110008000e0007000c0005000a000400080003000700020005000200040001000300010002000000020000000100000001
private theorem row7_10_2_4 : agrees [7,10,2,4] row7_10_2_4Code :=
  check_row 7 (by decide) _ _ _ row10_2_4 (by decide +kernel)

private def row8_3_10_4Code : ℕ := 0x17e018c0169017e015c01690148015c013c01480129013c011e0129010c011e0102010c00f1010200e800f100d800e800cf00d800c100cf00b900c100ab00b900a400ab009700a40091009700850091007f00850074007f006f00740065006f006000650057006000530057004a00530047004a003f0047003c003f0035003c00320035002c0032002a002c0024002a00220024001d0022001c001d0017001c001600170012001600110012000e0011000d000e000a000d000a000a0007000a000700070005000700050005000300050003000300020003000200020001000200010001000000010001000000000001
private theorem row8_3_10_4 : agrees [8,3,10,4] row8_3_10_4Code :=
  check_row 8 (by decide) _ _ _ row3_10_4 (by decide +kernel)

private def row8_4_2_1Code : ℕ := 0x145014501360136012701270118f118f10ae10ae0fdc0fdc0f0a0f0a0e460e460d820d820ccc0ccc0c160c160b6d0b6d0ac40ac40a280a28098c098c08fc08fc086c086c07e807e80764076406eb06eb0672067206040604059605960532053204ce04ce04740474041a041a03c903c9037803780330033002e802e802a802a8026802680230023001f801f801c701c701960196016c016c01420142011e011e00fa00fa00dc00dc00be00be00a500a5008c008c0078007800640064005400540044004400380038002c002c00230023001a001a00140014000e000e000a000a00060006000400040002000200010001
private theorem row8_4_2_1 : agrees [8,4,2,1] row8_4_2_1Code :=
  check_row 8 (by decide) _ _ _ row4_2_1 (by decide +kernel)

private def row10_3_2_4Code : ℕ := 0x58b05cf0549058b0509054904cb0509048f04cb0455048f041d045503e7041d03b303e7038003b3035003800321035002f4032102c902f4029f02c90277029f02510277022c02510209022c01e7020901c701e701a801c7018b01a8016f018b0154016f013b01540123013b010c012300f7010c00e200f700cf00e200bd00cf00ac00bd009c00ac008d009c007f008d0072007f00660072005b00660050005b00470050003e00470036003e002f00360028002f00220028001d00220018001d0014001800100014000d0010000a000d0008000a00060008000400060003000400020003000100020001000100000001
private theorem row10_3_2_4 : agrees [10,3,2,4] row10_3_2_4Code :=
  check_row 10 (by decide) _ _ _ row3_2_4 (by decide +kernel)


private def zrow (ws : List ℕ) (code : ℕ) (n : ℤ) : ℤ :=
  if n < ws.sum then 0 else digit code (n - ws.sum).toNat

private theorem zrow_neg (ws : List ℕ) (code : ℕ) {n : ℤ} (h : n < 0) : zrow ws code n = 0 := by
  simp only [zrow, if_pos (show n < (ws.sum : ℤ) by omega)]

private theorem zrow_eq {ws : List ℕ} {code : ℕ} (h : agrees ws code) (n : ℤ) (hn : n < 120) :
    zterm ws n = zrow ws code n := by
  simp only [zterm, zways, zrow]
  split_ifs <;> try omega
  rw [h _ (by omega)]

private def totalCode : ℕ := 0x24fb219523161fd7211e1e061f4b1c581d9a1a9b1bd819301a38178618b61628172914bc15b9136e14681213130810fd11c50fb410a00ead0f6c0d950e550c9d0d580b980c4d0acd0b5e09d70a86091609a3084f08d6079e082106e10762065506b805a4062205270583049c04f60425047d03a703fc034e038c02dc032c028b02c40236026d01f0022401a001d301710192012e015b0105012100d400f100af00cc008a00a2007600800055006a0044004f002f003b0025002e0017001d001100140009000d000500070002000300010001000000000000000000000000000000000000000000000000000000000000
private def localTotal (n : ℤ) : ℤ := if n < 0 then 0 else digit totalCode n.toNat
private theorem local_eq (n : ℤ) (hn : n < 120) : ztotal n = localTotal n := by
  unfold ztotal
  rw [zrow_eq row8_4_2_1 n hn, zrow_eq row7_4_2_8 n hn, zrow_eq row6_4_8_1 n hn, zrow_eq row6_4_7_8 n hn, zrow_eq row5_4_7_6 n hn, zrow_eq row6_4_7 n hn, zrow_eq row10_3_2_4 n hn, zrow_eq row8_3_10_4 n hn, zrow_eq row7_10_2_4 n hn, zrow_eq row7_8_10_4 n hn, zrow_eq row5_8_7_4 n hn, zrow_eq row7_8_4 n hn, zrow_eq row6_10_7_5 n hn, zrow_eq row6_10_2_7 n hn, zrow_eq row6_8_10_5 n hn, zrow_eq row6_10_5 n hn, zrow_eq row6_3_10_8 n hn, zrow_eq row6_3_2_10 n hn, zrow_eq row4_8_6_5 n hn, zrow_eq row4_3_6_8 n hn]
  by_cases h : n < 0
  · simp only [zrow_neg _ _ h, localTotal, if_pos h, add_zero]
  · have tab : ∀ i : Fin 120, zrow [8,4,2,1] row8_4_2_1Code i.val + zrow [7,4,2,8] row7_4_2_8Code i.val + zrow [6,4,8,1] row6_4_8_1Code i.val + zrow [6,4,7,8] row6_4_7_8Code i.val + zrow [5,4,7,6] row5_4_7_6Code i.val + zrow [6,4,7] row6_4_7Code i.val + zrow [10,3,2,4] row10_3_2_4Code i.val + zrow [8,3,10,4] row8_3_10_4Code i.val + zrow [7,10,2,4] row7_10_2_4Code i.val + zrow [7,8,10,4] row7_8_10_4Code i.val + zrow [5,8,7,4] row5_8_7_4Code i.val + zrow [7,8,4] row7_8_4Code i.val + zrow [6,10,7,5] row6_10_7_5Code i.val + zrow [6,10,2,7] row6_10_2_7Code i.val + zrow [6,8,10,5] row6_8_10_5Code i.val + zrow [6,10,5] row6_10_5Code i.val + zrow [6,3,10,8] row6_3_10_8Code i.val + zrow [6,3,2,10] row6_3_2_10Code i.val + zrow [4,8,6,5] row4_8_6_5Code i.val + zrow [4,3,6,8] row4_3_6_8Code i.val = localTotal i.val := by decide +kernel
    have eqn : (n.toNat : ℤ) = n := by omega
    simpa only [eqn] using tab ⟨n.toNat, by omega⟩

private theorem diffs_local (ps : List ℕ) (f g : ℤ → ℤ) (b : ℤ)
    (h : ∀ n < b, f n = g n) : ∀ n < b, diffs ps f n = diffs ps g n := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    intro n hn
    change diffs ps f n - diffs ps f (n-p) = diffs ps g n - diffs ps g (n-p)
    rw [ih n hn, ih (n-p) (by omega)]

private def localDelta (t n : ℤ) := localTotal (n+t) - localTotal n

private theorem seed (ps : List ℕ) (t : ℤ) (ht : t ≤ 1)
    (h : ∀ i : Fin 60, 0 ≤ diffs ps (localDelta t) (2*(i.val : ℤ))) :
    ∀ i : Fin 60, 0 ≤ diffs ps (delta t) (2*(i.val : ℤ)) := by
  intro i
  rw [diffs_local ps (delta t) (localDelta t) 119 (fun n hn ↦ by
    simp only [delta, localDelta, local_eq n (by omega), local_eq (n+t) (by omega)]) _
    (by have := i.isLt; omega)]
  exact h i

private theorem positive0 (m : ℕ) : 0 ≤ delta (-1) (2*m) := by
  have h0 := lift_pos 15 (by decide) (by decide) (diffs [42,24,20] (delta (-1)))
    (seed [42,24,20] (-1) (by decide) (by decide +kernel)) (delta_tail (-1) (by decide))
  have h1 := lift_pos 21 (by decide) (by decide) (diffs [24,20] (delta (-1)))
    (seed [24,20] (-1) (by decide) (by decide +kernel)) (fun u _ ↦ h0 u)
  have h2 := lift_pos 12 (by decide) (by decide) (diffs [20] (delta (-1)))
    (seed [20] (-1) (by decide) (by decide +kernel)) (fun u _ ↦ h1 u)
  have h3 := lift_pos 10 (by decide) (by decide) (diffs [] (delta (-1)))
    (seed [] (-1) (by decide) (by decide +kernel)) (fun u _ ↦ h2 u)
  exact h3 m

private theorem positive1 (m : ℕ) : 0 ≤ delta 1 (2*m) := by
  have h0 := lift_pos 15 (by decide) (by decide) (diffs [42,24,20] (delta 1))
    (seed [42,24,20] 1 (by decide) (by decide +kernel)) (delta_tail 1 (by decide))
  have h1 := lift_pos 21 (by decide) (by decide) (diffs [24,20] (delta 1))
    (seed [24,20] 1 (by decide) (by decide +kernel)) (fun u _ ↦ h0 u)
  have h2 := lift_pos 12 (by decide) (by decide) (diffs [20] (delta 1))
    (seed [20] 1 (by decide) (by decide +kernel)) (fun u _ ↦ h1 u)
  have h3 := lift_pos 10 (by decide) (by decide) (diffs [] (delta 1))
    (seed [] 1 (by decide) (by decide +kernel)) (fun u _ ↦ h2 u)
  exact h3 m

end FourParts

open FourParts in
theorem OMA.solution : OMA.R_oeis_a275972_R1.H1 := by
  intro n hn he
  change (parts n).card ≤ (parts (n-1)).card ∧ (parts n).card ≤ (parts (n+1)).card
  simp only [parts_eq]
  obtain ⟨m,hm⟩ := he
  have hl := positive0 m
  have hr := positive1 m
  have e : 2*(m : ℤ) = n := by omega
  have el : (n : ℤ) + -1 = (↑(n-1) : ℤ) := by omega
  have er : (n : ℤ) + 1 = (↑(n+1) : ℤ) := by omega
  simp only [delta, e, el, er, ztotal_nat] at hl hr
  omega
