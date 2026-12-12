import OMAStatements.S_mo_321546

namespace OMA.S_mo_321546

section Part1

private theorem grp_inv_inv {G : Type} (gG : Grp G) (a : G) : gG.inv (gG.inv a) = a := by
  have h1 : gG.mul (gG.inv a) (gG.inv (gG.inv a)) = gG.mul (gG.inv a) a := by
    rw [gG.mul_inv, gG.inv_mul]
  have h2 := congrArg (gG.mul a) h1
  rw [← gG.mul_assoc, ← gG.mul_assoc, gG.mul_inv, gG.one_mul, gG.one_mul] at h2
  exact h2

private theorem desc_mono {G : Type} {gG : Grp G} (S : NormalDescSystem gG) :
    ∀ {i j : Nat} {h : G}, i ≤ j → S.mem j h → S.mem i h := by
  intro i j h hle hj
  have hdiff : ∀ d (k : Nat), S.mem (k + d) h → S.mem k h := by
    intro d
    induction d with
    | zero => intro k hk; exact hk
    | succ d ih =>
      intro k hk
      exact ih k (S.desc (k + d) hk)
  have heq : i + (j - i) = j := Nat.add_sub_of_le hle
  exact hdiff (j - i) i (heq.symm ▸ hj)

private theorem part1_smooth
    (G M : Type) (gG : Grp G) (mM : GMod gG M) (S : NormalDescSystem gG) :
    IsGSubmod mM (IsSmooth mM S) ∧
    (∀ (N : Type) (mN : GMod gG N) (φ : GModHom mN mM),
      (∀ n : N, IsSmooth mN S n) → ∀ n : N, IsSmooth mM S (φ.toFun n)) ∧
    (∀ (A B C : Type) (mA : GMod gG A) (mB : GMod gG B) (mC : GMod gG C)
        (f : GModHom mA mB) (g : GModHom mB mC),
      (∀ a₁ a₂, f.toFun a₁ = f.toFun a₂ → a₁ = a₂) →
      (∀ b, g.toFun b = mC.ab.zero ↔ ∃ a, f.toFun a = b) →
      (∀ a, IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a)) ∧
      (∀ b, IsSmooth mB S b →
        (g.toFun b = mC.ab.zero ↔ ∃ a, IsSmooth mA S a ∧ f.toFun a = b))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨0, fun h _ => mM.act_zero h⟩
    · intro x y ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨max i j, fun h hh => ?_⟩
      rw [mM.act_add, hi h (desc_mono S (Nat.le_max_left i j) hh),
          hj h (desc_mono S (Nat.le_max_right i j) hh)]
    · intro x ⟨i, hi⟩
      refine ⟨i, fun h hh => ?_⟩
      rw [mM.act_neg, hi h hh]
    · intro g x ⟨i, hi⟩
      refine ⟨i, fun h hh => ?_⟩
      have hconj : S.mem i (gG.mul (gG.mul (gG.inv g) h) g) := by
        have hn := S.normal i (gG.inv g) hh
        rw [grp_inv_inv gG g] at hn
        exact hn
      have hact := hi _ hconj
      have hstep : mM.act h (mM.act g x) = mM.act g (mM.act (gG.mul (gG.mul (gG.inv g) h) g) x) := by
        rw [← mM.act_mul, ← mM.act_mul, ← gG.mul_assoc g (gG.mul (gG.inv g) h) g,
            ← gG.mul_assoc g (gG.inv g) h, gG.mul_inv, gG.one_mul]
      rw [hstep, hact]
  · intro N mN φ hsm n
    rcases hsm n with ⟨i, hi⟩
    refine ⟨i, fun h hh => ?_⟩
    rw [← φ.map_act, hi h hh]
  · intro A B C mA mB mC f g hfinj hex
    have hiff : ∀ a, IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a) := by
      intro a
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, fun h hh => by rw [← f.map_act, hi h hh]⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, fun h hh => ?_⟩
        apply hfinj
        rw [f.map_act, hi h hh]
    refine ⟨hiff, ?_⟩
    intro b hb
    constructor
    · intro hgb
      rcases (hex b).mp hgb with ⟨a, rfl⟩
      exact ⟨a, (hiff a).mpr hb, rfl⟩
    · rintro ⟨a, _, rfl⟩
      exact (hex (f.toFun a)).mpr ⟨a, rfl⟩

end Part1

section Part2

private theorem iterStep_add (D : SeqDirSys) (i d₁ d₂ : Nat) (x : D.obj i) :
    iterStep D (i + d₁) d₂ (iterStep D i d₁ x) =
      (Nat.add_assoc i d₁ d₂).symm ▸ iterStep D i (d₁ + d₂) x := by
  induction d₂ with
  | zero => rfl
  | succ d ih =>
    dsimp [iterStep]
    rw [ih]
    have htr : ∀ {m₁ m₂ : Nat} (e : m₁ = m₂) (y : D.obj m₁),
        D.step m₂ (e ▸ y) = congrArg (· + 1) e ▸ D.step m₁ y := by
      intro m₁ m₂ e y
      cases e
      rfl
    exact htr (Nat.add_assoc i d₁ d).symm _

private theorem eq_rec_trans {D : SeqDirSys} {m₁ m₂ m₃ : Nat}
    (e₁ : m₁ = m₂) (e₂ : m₂ = m₃) (x : D.obj m₁) :
    e₂ ▸ (e₁ ▸ x) = (e₁.trans e₂) ▸ x := by
  cases e₁
  cases e₂
  rfl

private theorem trans_eq_of_heq {D : SeqDirSys} {i j : Nat} (h₁ h₂ : i ≤ j) (x : D.obj i) :
    trans D i j h₁ x = trans D i j h₂ x := rfl

private theorem trans_refl (D : SeqDirSys) (i : Nat) (x : D.obj i) :
    trans D i i (Nat.le_refl i) x = x := by
  unfold trans
  have hgen : ∀ d (hd : d = 0) (e : i + d = i), e ▸ iterStep D i d x = x := by
    intro d hd e
    cases hd
    rfl
  exact hgen (i - i) (Nat.sub_self i) (Nat.add_sub_of_le (Nat.le_refl i))

private theorem trans_step (D : SeqDirSys) (i : Nat) (x : D.obj i) :
    trans D i (i + 1) (Nat.le_succ i) x = D.step i x := by
  unfold trans
  have hgen : ∀ d (hd : d = 1) (e : i + d = i + 1), e ▸ iterStep D i d x = D.step i x := by
    intro d hd e
    cases hd
    rfl
  exact hgen (i + 1 - i) (by omega) (Nat.add_sub_of_le (Nat.le_succ i))

private theorem trans_comp (D : SeqDirSys) (i j k : Nat) (h1 : i ≤ j) (h2 : j ≤ k) (x : D.obj i) :
    trans D j k h2 (trans D i j h1 x) = trans D i k (Nat.le_trans h1 h2) x := by
  unfold trans
  have hiter_tr : ∀ {a b : Nat} (e : a = b) (d : Nat) (y : D.obj a),
      iterStep D b d (e ▸ y) = (congrArg (· + d) e) ▸ iterStep D a d y := by
    intro a b e d y
    cases e
    rfl
  rw [hiter_tr (Nat.add_sub_of_le h1) (k - j) (iterStep D i (j - i) x)]
  rw [iterStep_add D i (j - i) (k - j) x]
  rw [eq_rec_trans, eq_rec_trans]
  have hd : (j - i) + (k - j) = k - i := by omega
  have hgen : ∀ (d₁ d₂ : Nat) (hd' : d₁ = d₂) (e₁ : i + d₁ = k) (e₂ : i + d₂ = k),
      e₁ ▸ iterStep D i d₁ x = e₂ ▸ iterStep D i d₂ x := by
    intro d₁ d₂ hd' e₁ e₂
    cases hd'
    rfl
  exact hgen ((j - i) + (k - j)) (k - i) hd _ (Nat.add_sub_of_le (Nat.le_trans h1 h2))

private theorem colimRel_refl (D : SeqDirSys) (a : Sigma D.obj) : ColimRel D a a :=
  ⟨a.1, Nat.le_refl a.1, Nat.le_refl a.1, rfl⟩

private theorem colimRel_symm (D : SeqDirSys) {a b : Sigma D.obj} (h : ColimRel D a b) :
    ColimRel D b a := by
  rcases h with ⟨k, ha, hb, heq⟩
  exact ⟨k, hb, ha, heq.symm⟩

private theorem colimRel_trans (D : SeqDirSys) {a b c : Sigma D.obj}
    (h1 : ColimRel D a b) (h2 : ColimRel D b c) : ColimRel D a c := by
  rcases h1 with ⟨k₁, ha₁, hb₁, heq₁⟩
  rcases h2 with ⟨k₂, hb₂, hc₂, heq₂⟩
  let k := max k₁ k₂
  have hk1 : k₁ ≤ k := Nat.le_max_left k₁ k₂
  have hk2 : k₂ ≤ k := Nat.le_max_right k₁ k₂
  refine ⟨k, Nat.le_trans ha₁ hk1, Nat.le_trans hc₂ hk2, ?_⟩
  rw [← trans_comp D a.1 k₁ k ha₁ hk1 a.2, heq₁,
      trans_comp D b.1 k₁ k hb₁ hk1 b.2,
      ← trans_comp D b.1 k₂ k hb₂ hk2 b.2, heq₂,
      trans_comp D c.1 k₂ k hc₂ hk2 c.2]

private theorem colimIn_eq_iff (D : SeqDirSys) (i j : Nat) (x : D.obj i) (y : D.obj j) :
    colimIn D i x = colimIn D j y ↔ ColimRel D ⟨i, x⟩ ⟨j, y⟩ := by
  constructor
  · intro h
    let P : Colim D → Prop :=
      Quot.lift (fun c => ColimRel D ⟨i, x⟩ c) (fun _ _ hc =>
        propext ⟨fun h1 => colimRel_trans D h1 hc,
                 fun h2 => colimRel_trans D h2 (colimRel_symm D hc)⟩)
    have h0 : P (colimIn D i x) := colimRel_refl D ⟨i, x⟩
    rw [h] at h0
    exact h0
  · intro h
    exact Quot.sound h

private theorem colimIn_trans (D : SeqDirSys) (i j : Nat) (h : i ≤ j) (x : D.obj i) :
    colimIn D j (trans D i j h x) = colimIn D i x := by
  apply Quot.sound
  refine ⟨j, Nat.le_refl j, h, ?_⟩
  rw [trans_refl]

private theorem cofinal_mono_le (φ : CofinalSeq) : ∀ {j₁ j₂ : Nat}, j₁ ≤ j₂ → φ.fn j₁ ≤ φ.fn j₂ := by
  intro j₁ j₂ hle
  have hdiff : ∀ d (k : Nat), φ.fn k ≤ φ.fn (k + d) := by
    intro d
    induction d with
    | zero => intro k; exact Nat.le_refl _
    | succ d ih =>
      intro k
      exact Nat.le_trans (ih k) (φ.mono (k + d))
  have heq : j₁ + (j₂ - j₁) = j₂ := Nat.add_sub_of_le hle
  rw [← heq]
  exact hdiff (j₂ - j₁) j₁

private theorem subDirSys_trans (D : SeqDirSys) (φ : CofinalSeq)
    (j₁ j₂ : Nat) (h : j₁ ≤ j₂) (x : D.obj (φ.fn j₁)) :
    trans (subDirSys D φ) j₁ j₂ h x =
      trans D (φ.fn j₁) (φ.fn j₂) (cofinal_mono_le φ h) x := by
  have hiter : ∀ d, iterStep (subDirSys D φ) j₁ d x =
      trans D (φ.fn j₁) (φ.fn (j₁ + d)) (cofinal_mono_le φ (Nat.le_add_right j₁ d)) x := by
    intro d
    induction d with
    | zero =>
      dsimp [iterStep]
      exact (trans_refl D (φ.fn j₁) x).symm
    | succ d ih =>
      dsimp [iterStep]
      rw [ih]
      exact trans_comp D (φ.fn j₁) (φ.fn (j₁ + d)) (φ.fn (j₁ + d + 1)) (cofinal_mono_le φ (Nat.le_add_right j₁ d)) (φ.mono (j₁ + d)) x
  unfold trans
  have hsub := hiter (j₂ - j₁)
  have htr : ∀ {a b : Nat} (e : a = b) (hle : j₁ ≤ a) (hle' : j₁ ≤ b),
      e ▸ trans D (φ.fn j₁) (φ.fn a) (cofinal_mono_le φ hle) x =
        trans D (φ.fn j₁) (φ.fn b) (cofinal_mono_le φ hle') x := by
    intro a b e hle hle'
    cases e
    rfl
  rw [hsub]
  exact htr (Nat.add_sub_of_le h) (Nat.le_add_right j₁ (j₂ - j₁)) h

private theorem part2_cofinal :
    (∀ (G M : Type) (gG : Grp G) (mM : GMod gG M) (S T : NormalDescSystem gG),
      CofinalSystems S T → ∀ m, IsSmooth mM S m ↔ IsSmooth mM T m) ∧
    (∀ (D : SeqDirSys) (φ : CofinalSeq),
      ∃ (toColim : Colim (subDirSys D φ) → Colim D)
        (fromColim : Colim D → Colim (subDirSys D φ)),
        (∀ j x, toColim (colimIn (subDirSys D φ) j x) = colimIn D (φ.fn j) x) ∧
        (∀ y, toColim (fromColim y) = y) ∧
        (∀ x, fromColim (toColim x) = x)) := by
  constructor
  · intro G M gG mM S T ⟨hST, hTS⟩ m
    constructor
    · rintro ⟨i, hi⟩
      rcases hST i with ⟨j, hj⟩
      exact ⟨j, fun h hh => hi h (hj h hh)⟩
    · rintro ⟨j, hj⟩
      rcases hTS j with ⟨i, hi⟩
      exact ⟨i, fun h hh => hj h (hi h hh)⟩
  · intro D φ
    let toColim : Colim (subDirSys D φ) → Colim D :=
      Quot.lift (fun a => colimIn D (φ.fn a.1) a.2) (by
        intro a b hab
        rcases hab with ⟨k, ha, hb, heq⟩
        rw [subDirSys_trans D φ a.1 k ha a.2, subDirSys_trans D φ b.1 k hb b.2] at heq
        exact Quot.sound ⟨φ.fn k, cofinal_mono_le φ ha, cofinal_mono_le φ hb, heq⟩)
    let fromColim : Colim D → Colim (subDirSys D φ) :=
      Quot.lift
        (fun a => colimIn (subDirSys D φ) (φ.cofinalIdx a.1)
          (trans D a.1 (φ.fn (φ.cofinalIdx a.1)) (φ.cofinal_le a.1) a.2))
        (by
          intro a b hab
          rcases hab with ⟨k, ha, hb, heq⟩
          let j := max (max (φ.cofinalIdx a.1) (φ.cofinalIdx b.1)) (φ.cofinalIdx k)
          have hja : φ.cofinalIdx a.1 ≤ j :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
          have hjb : φ.cofinalIdx b.1 ≤ j :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          have hjk : φ.cofinalIdx k ≤ j := Nat.le_max_right _ _
          have hkfj : k ≤ φ.fn j := Nat.le_trans (φ.cofinal_le k) (cofinal_mono_le φ hjk)
          apply Quot.sound
          refine ⟨j, hja, hjb, ?_⟩
          rw [subDirSys_trans D φ (φ.cofinalIdx a.1) j hja,
              subDirSys_trans D φ (φ.cofinalIdx b.1) j hjb,
              trans_comp D a.1 (φ.fn (φ.cofinalIdx a.1)) (φ.fn j),
              trans_comp D b.1 (φ.fn (φ.cofinalIdx b.1)) (φ.fn j),
              ← trans_comp D a.1 k (φ.fn j) ha hkfj a.2,
              heq,
              trans_comp D b.1 k (φ.fn j) hb hkfj b.2])
    refine ⟨toColim, fromColim, fun j x => rfl, ?_, ?_⟩
    · intro y
      induction y using Quot.ind with | _ a =>
      exact colimIn_trans D a.1 (φ.fn (φ.cofinalIdx a.1)) (φ.cofinal_le a.1) a.2
    · intro x
      induction x using Quot.ind with | _ a =>
      rcases a with ⟨j₀, m⟩
      let j := max j₀ (φ.cofinalIdx (φ.fn j₀))
      have h1 : φ.cofinalIdx (φ.fn j₀) ≤ j := Nat.le_max_right _ _
      have h2 : j₀ ≤ j := Nat.le_max_left _ _
      apply Quot.sound
      refine ⟨j, h1, h2, ?_⟩
      have hL : trans (subDirSys D φ) (φ.cofinalIdx (φ.fn j₀)) j h1
          (trans D (φ.fn j₀) (φ.fn (φ.cofinalIdx (φ.fn j₀))) (φ.cofinal_le (φ.fn j₀)) m) =
          trans D (φ.fn j₀) (φ.fn j) (cofinal_mono_le φ h2) m :=
        (subDirSys_trans D φ (φ.cofinalIdx (φ.fn j₀)) j h1 _).trans
          (trans_comp D (φ.fn j₀) (φ.fn (φ.cofinalIdx (φ.fn j₀))) (φ.fn j)
            (φ.cofinal_le (φ.fn j₀)) (cofinal_mono_le φ h1) m)
      have hR : trans (subDirSys D φ) j₀ j h2 m =
          trans D (φ.fn j₀) (φ.fn j) (cofinal_mono_le φ h2) m :=
        subDirSys_trans D φ j₀ j h2 m
      exact hL.trans hR.symm

end Part2

section Part3And4

private theorem ab_zero_eq {M : Type} (ab : AbGrp M) (x : M) (h : ab.add x x = x) :
    x = ab.zero := by
  have h1 := congrArg (fun y => ab.add y (ab.neg x)) h
  rw [ab.add_assoc, ab.add_neg, ab.add_comm x ab.zero, ab.zero_add] at h1
  exact h1

private theorem resZHom_one {M : Type} (ab : AbGrp M) (p : Nat) (f : SubgroupZHom ab) :
    (resZHom ab p f).toFun 1 = nsmul ab p (f.toFun 1) := by
  have h0 : f.toFun 0 = ab.zero := by
    apply ab_zero_eq ab (f.toFun 0)
    rw [← f.map_add 0 0]
    rfl
  have hnat : ∀ n : Nat, f.toFun (n : Int) = nsmul ab n (f.toFun 1) := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih =>
      dsimp only [nsmul]
      have heq : ((k + 1 : Nat) : Int) = (k : Int) + (1 : Int) := Int.natCast_succ k
      rw [heq, f.map_add (k : Int) (1 : Int), ih]
  dsimp [resZHom]
  rw [Int.mul_one]
  exact hnat p

private theorem mulP_iterStep {M : Type} (ab : AbGrp M) (p i d : Nat) (m : M) :
    iterStep (mulPDirSys ab p) i d m = iterFn (nsmul ab p) d m := by
  induction d with
  | zero => rfl
  | succ k ih =>
    change nsmul ab p (iterStep (mulPDirSys ab p) i k m) = nsmul ab p (iterFn (nsmul ab p) k m)
    rw [ih]

private theorem mulP_trans {M : Type} (ab : AbGrp M) (p i j : Nat) (h : i ≤ j) (m : M) :
    trans (mulPDirSys ab p) i j h m = iterFn (nsmul ab p) (j - i) m := by
  unfold trans
  have hcast : ∀ {a b : Nat} (e : a = b) (x : (mulPDirSys ab p).obj a),
      (e ▸ x : (mulPDirSys ab p).obj b) = x := by
    intro a b e x
    cases e
    rfl
  exact (hcast (Nat.add_sub_of_le h) _).trans (mulP_iterStep ab p i (j - i) m)

private theorem iterFn_comm {X : Type} (f : X → X) (d : Nat) (x : X) :
    iterFn f d (f x) = f (iterFn f d x) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    dsimp [iterFn]
    rw [ih]

private theorem iterFn_inj {X : Type} {f : X → X}
    (hf : ∀ a b, f a = f b → a = b) (d : Nat) :
    ∀ a b, iterFn f d a = iterFn f d b → a = b := by
  induction d with
  | zero => intro a b h; exact h
  | succ k ih =>
    intro a b h
    exact ih a b (hf _ _ h)

private theorem part3_charp {M : Type} (ab : AbGrp M) (p : Nat)
    (htors : ∀ m : M, nsmul ab p m = ab.zero) :
    ∀ x y : Colim (mulPDirSys ab p), x = y := by
  intro x y
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  let k := max a.1 b.1 + 1
  have ha : a.1 ≤ k := Nat.le_trans (Nat.le_max_left a.1 b.1) (Nat.le_succ _)
  have hb : b.1 ≤ k := Nat.le_trans (Nat.le_max_right a.1 b.1) (Nat.le_succ _)
  apply Quot.sound
  refine ⟨k, ha, hb, ?_⟩
  rw [mulP_trans ab p a.1 k ha a.2, mulP_trans ab p b.1 k hb b.2]
  have hka : k - a.1 = (k - a.1 - 1) + 1 := by omega
  have hkb : k - b.1 = (k - b.1 - 1) + 1 := by omega
  rw [hka, hkb]
  dsimp [iterFn]
  rw [htors, htors]

private theorem part3_torsion_free {M : Type} (ab : AbGrp M) (p : Nat)
    (hinj : ∀ m₁ m₂ : M, nsmul ab p m₁ = nsmul ab p m₂ → m₁ = m₂) :
    (∀ m₁ m₂ : M, colimIn (mulPDirSys ab p) 0 m₁ = colimIn (mulPDirSys ab p) 0 m₂ → m₁ = m₂) ∧
    (∃ mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p),
      (∀ i m, mulP (colimIn (mulPDirSys ab p) i m) =
        colimIn (mulPDirSys ab p) i (nsmul ab p m)) ∧
      (∀ z₁ z₂, mulP z₁ = mulP z₂ → z₁ = z₂) ∧
      (∀ z, ∃ w, mulP w = z) ∧
      (∀ z, ∃ (k : Nat) (m : M), iterFn mulP k z = colimIn (mulPDirSys ab p) 0 m)) := by
  constructor
  · intro m₁ m₂ heq
    rcases (colimIn_eq_iff (mulPDirSys ab p) 0 0 m₁ m₂).mp heq with ⟨k, h1, h2, htr⟩
    rw [mulP_trans ab p 0 k h1 m₁, mulP_trans ab p 0 k h2 m₂] at htr
    exact iterFn_inj hinj (k - 0) m₁ m₂ htr
  · let mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p) :=
      Quot.lift (fun a => colimIn (mulPDirSys ab p) a.1 (nsmul ab p a.2)) (by
        rintro ⟨i, m⟩ ⟨j, n⟩ ⟨k, ha, hb, heq⟩
        have h1 : iterFn (nsmul ab p) (k - i) m = iterFn (nsmul ab p) (k - j) n :=
          (mulP_trans ab p i k ha m).symm.trans (heq.trans (mulP_trans ab p j k hb n))
        apply Quot.sound
        refine ⟨k, ha, hb, ?_⟩
        exact (mulP_trans ab p i k ha (nsmul ab p m)).trans
          ((iterFn_comm (nsmul ab p) (k - i) m).trans
            ((congrArg (nsmul ab p) h1).trans
              ((iterFn_comm (nsmul ab p) (k - j) n).symm.trans
                (mulP_trans ab p j k hb (nsmul ab p n)).symm))))
    refine ⟨mulP, fun i m => rfl, ?_, ?_, ?_⟩
    · intro z₁ z₂
      induction z₁ using Quot.ind with | _ a =>
      induction z₂ using Quot.ind with | _ b =>
      rcases a with ⟨i, m⟩
      rcases b with ⟨j, n⟩
      intro heq
      rcases (colimIn_eq_iff (mulPDirSys ab p) i j (nsmul ab p m) (nsmul ab p n)).mp heq with
        ⟨k, ha, hb, htr⟩
      have h1 : nsmul ab p (iterFn (nsmul ab p) (k - i) m) =
          nsmul ab p (iterFn (nsmul ab p) (k - j) n) :=
        (iterFn_comm (nsmul ab p) (k - i) m).symm.trans
          ((mulP_trans ab p i k ha (nsmul ab p m)).symm.trans
            (htr.trans
              ((mulP_trans ab p j k hb (nsmul ab p n)).trans
                (iterFn_comm (nsmul ab p) (k - j) n))))
      have htr' := hinj _ _ h1
      apply Quot.sound
      refine ⟨k, ha, hb, ?_⟩
      exact (mulP_trans ab p i k ha m).trans (htr'.trans (mulP_trans ab p j k hb n).symm)
    · intro z
      induction z using Quot.ind with | _ a =>
      rcases a with ⟨i, m⟩
      refine ⟨colimIn (mulPDirSys ab p) (i + 1) m, ?_⟩
      apply Quot.sound
      refine ⟨i + 1, Nat.le_refl (i + 1), Nat.le_succ i, ?_⟩
      have hsub : i + 1 - i = 1 := by omega
      have hL : trans (mulPDirSys ab p) (i + 1) (i + 1) (Nat.le_refl (i + 1)) (nsmul ab p m) =
          nsmul ab p m := trans_refl (mulPDirSys ab p) (i + 1) (nsmul ab p m)
      have hR : trans (mulPDirSys ab p) i (i + 1) (Nat.le_succ i) m = nsmul ab p m :=
        (mulP_trans ab p i (i + 1) (Nat.le_succ i) m).trans (by rw [hsub]; rfl)
      exact hL.trans hR.symm
    · intro z
      induction z using Quot.ind with | _ a =>
      rcases a with ⟨i, m⟩
      refine ⟨i, m, ?_⟩
      have hiter : ∀ k (j : Nat) (x : M),
          iterFn mulP k (colimIn (mulPDirSys ab p) j x) =
            colimIn (mulPDirSys ab p) j (iterFn (nsmul ab p) k x) := by
        intro k
        induction k with
        | zero => intro j x; rfl
        | succ k ih =>
          intro j x
          dsimp [iterFn]
          rw [ih j x]
          rfl
      change iterFn mulP i (colimIn (mulPDirSys ab p) i m) = colimIn (mulPDirSys ab p) 0 m
      rw [hiter i i m]
      apply Quot.sound
      refine ⟨i, Nat.le_refl i, Nat.zero_le i, ?_⟩
      have hL : trans (mulPDirSys ab p) i i (Nat.le_refl i) (iterFn (nsmul ab p) i m) =
          iterFn (nsmul ab p) i m :=
        trans_refl (mulPDirSys ab p) i (iterFn (nsmul ab p) i m)
      have hR : trans (mulPDirSys ab p) 0 i (Nat.zero_le i) m = iterFn (nsmul ab p) i m :=
        (mulP_trans ab p 0 i (Nat.zero_le i) m).trans (by rw [Nat.sub_zero])
      exact hL.trans hR.symm

private theorem nsmul_intAb (p : Nat) (a : Int) : nsmul intAb p a = (p : Int) * a := by
  induction p with
  | zero =>
    change (0 : Int) = (0 : Int) * a
    exact (Int.zero_mul a).symm
  | succ k ih =>
    change nsmul intAb k a + a = ((k + 1 : Nat) : Int) * a
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem nsmul_finModAb (p : Nat) (hp : 0 < p) (n : Nat) (a : Fin p) :
    (nsmul (finModAb p hp) n a).val = (n * a.val) % p := by
  induction n with
  | zero =>
    change 0 = (0 * a.val) % p
    rw [Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    change ((nsmul (finModAb p hp) k a).val + a.val) % p = ((k + 1) * a.val) % p
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private theorem part4_examples (p : Nat) (hp : 2 ≤ p) :
    (∀ a b : Int, colimIn (mulPDirSys intAb p) 0 a = colimIn (mulPDirSys intAb p) 0 b → a = b) ∧
    (colimIn (mulPDirSys intAb p) 0 (1 : Int) ≠ colimIn (mulPDirSys intAb p) 0 (0 : Int)) ∧
    (∀ x y : Colim (mulPDirSys (finModAb p (by omega)) p), x = y) := by
  have hint_inj : ∀ a b : Int, nsmul intAb p a = nsmul intAb p b → a = b := by
    intro a b h
    rw [nsmul_intAb, nsmul_intAb] at h
    have hp0 : (p : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hp0 h
  have hcol_inj := (part3_torsion_free intAb p hint_inj).1
  refine ⟨hcol_inj, ?_, ?_⟩
  · intro heq
    have h10 : (1 : Int) = 0 := hcol_inj 1 0 heq
    exact absurd h10 (by decide)
  · apply part3_charp (finModAb p (by omega)) p
    intro m
    apply Fin.ext
    rw [nsmul_finModAb p (by omega) p m, Nat.mul_mod_right]
    rfl

end Part3And4

end OMA.S_mo_321546

theorem OMA.solution : type_of% @OMA.S_mo_321546.main :=
  ⟨OMA.S_mo_321546.part1_smooth,
   OMA.S_mo_321546.part2_cofinal,
   ⟨fun _ ab p f => OMA.S_mo_321546.resZHom_one ab p f,
    fun _ ab p htors => OMA.S_mo_321546.part3_charp ab p htors,
    fun _ ab p hinj => OMA.S_mo_321546.part3_torsion_free ab p hinj⟩,
   OMA.S_mo_321546.part4_examples⟩
