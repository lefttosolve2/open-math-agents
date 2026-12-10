import OMAStatements.S_mo_296211

open OMA.S_mo_296211

namespace OMA.P_mo_296211

lemma bw {Γ Δ : List LaxForm} {A : LaxForm} (h : BindProv Γ A)
    (sub : ∀ B ∈ Γ, B ∈ Δ) : BindProv Δ A := by
  induction h generalizing Δ with
  | ax h => exact .ax (sub _ h)
  | botE _ ih => exact .botE (ih sub)
  | andI _ _ ih jh => exact .andI (ih sub) (jh sub)
  | andEL _ ih => exact .andEL (ih sub)
  | andER _ ih => exact .andER (ih sub)
  | orIL _ ih => exact .orIL (ih sub)
  | orIR _ ih => exact .orIR (ih sub)
  | orE _ _ _ ih jh kh =>
    exact .orE (ih sub) (jh (fun B hb => (List.mem_cons.mp hb).elim (fun e => List.mem_cons.mpr (Or.inl e)) (fun m => List.mem_cons.mpr (Or.inr (sub B m))))) (kh (fun B hb => (List.mem_cons.mp hb).elim (fun e => List.mem_cons.mpr (Or.inl e)) (fun m => List.mem_cons.mpr (Or.inr (sub B m)))))
  | impI _ ih => exact .impI (ih (fun B hb => (List.mem_cons.mp hb).elim (fun e => List.mem_cons.mpr (Or.inl e)) (fun m => List.mem_cons.mpr (Or.inr (sub B m)))))
  | impE _ _ ih jh => exact .impE (ih sub) (jh sub)
  | ret _ ih => exact .ret (ih sub)
  | bind _ _ ih jh => exact .bind (ih sub) (jh (fun B hb => (List.mem_cons.mp hb).elim (fun e => List.mem_cons.mpr (Or.inl e)) (fun m => List.mem_cons.mpr (Or.inr (sub B m)))))

lemma toBind {Γ A} (h : LaxProv Γ A) : BindProv Γ A := by
  induction h with
  | ax h => exact .ax h
  | botE _ ih => exact .botE ih
  | andI _ _ ih jh => exact .andI ih jh
  | andEL _ ih => exact .andEL ih
  | andER _ ih => exact .andER ih
  | orIL _ ih => exact .orIL ih
  | orIR _ ih => exact .orIR ih
  | orE _ _ _ ih jh kh => exact .orE ih jh kh
  | impI _ ih => exact .impI ih
  | impE _ _ ih jh => exact .impE ih jh
  | laxR _ ih => exact .ret ih
  | laxM _ ih => exact .bind ih (.ax (by simp))
  | @laxS Γ A B _ ih =>
    apply BindProv.bind (BindProv.andEL ih)
    apply BindProv.bind (bw (BindProv.andER ih) (fun X h => List.mem_cons.mpr (Or.inr h)))
    exact .ret (.andI (.ax (by simp)) (.ax (by simp)))
  | laxMono _ _ ih jh =>
    exact .bind jh (.ret (bw ih (fun X h => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))))

lemma toLax {Γ A} (h : BindProv Γ A) : LaxProv Γ A := by
  induction h with
  | ax h => exact .ax h
  | botE _ ih => exact .botE ih
  | andI _ _ ih jh => exact .andI ih jh
  | andEL _ ih => exact .andEL ih
  | andER _ ih => exact .andER ih
  | orIL _ ih => exact .orIL ih
  | orIR _ ih => exact .orIR ih
  | orE _ _ _ ih jh kh => exact .orE ih jh kh
  | impI _ ih => exact .impI ih
  | impE _ _ ih jh => exact .impE ih jh
  | ret _ ih => exact .laxR ih
  | @bind Γ A B _ _ ih jh =>
    have ha : LaxProv [LaxForm.and A (LaxForm.imp A (LaxForm.lax B))] (LaxForm.and A (LaxForm.imp A (LaxForm.lax B))) := .ax (by simp)
    have k : LaxProv [LaxForm.and A (LaxForm.imp A (LaxForm.lax B))] (LaxForm.lax B) :=
      .impE (.andER ha) (.andEL ha)
    exact .laxM (.laxMono k (.laxS (.andI ih (.laxR (.impI jh)))))

lemma ctxVal (M : StrongMonad) (ρ : Nat → Type) {Γ A} (h : A ∈ Γ) :
    Nonempty (evalCtx M ρ Γ → evalForm M ρ A) := by
  induction Γ with
  | nil => simp at h
  | cons B Γ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fun x => x.1⟩
    · obtain ⟨f⟩ := ih h
      exact ⟨fun x => f x.2⟩

lemma compSound (M : StrongMonad) (ρ : Nat → Type) {Γ A} (h : BindProv Γ A) :
    Nonempty (evalCtx M ρ Γ → evalForm M ρ A) := by
  induction h with
  | ax h => exact ctxVal M ρ h
  | botE _ ih => obtain ⟨f⟩ := ih; exact ⟨fun x => (f x).elim⟩
  | andI _ _ ih jh => obtain ⟨f⟩ := ih; obtain ⟨g⟩ := jh; exact ⟨fun x => (f x, g x)⟩
  | andEL _ ih => obtain ⟨f⟩ := ih; exact ⟨fun x => (f x).1⟩
  | andER _ ih => obtain ⟨f⟩ := ih; exact ⟨fun x => (f x).2⟩
  | orIL _ ih => obtain ⟨f⟩ := ih; exact ⟨fun x => Sum.inl (f x)⟩
  | orIR _ ih => obtain ⟨f⟩ := ih; exact ⟨fun x => Sum.inr (f x)⟩
  | orE _ _ _ ih jh kh =>
    obtain ⟨f⟩ := ih; obtain ⟨g⟩ := jh; obtain ⟨k⟩ := kh
    exact ⟨fun x => Sum.elim (fun a => g (a,x)) (fun b => k (b,x)) (f x)⟩
  | impI _ ih => obtain ⟨f⟩ := ih; exact ⟨fun x a => f (a,x)⟩
  | impE _ _ ih jh => obtain ⟨f⟩ := ih; obtain ⟨g⟩ := jh; exact ⟨fun x => f x (g x)⟩
  | ret _ ih => obtain ⟨f⟩ := ih; exact ⟨fun x => M.ret (f x)⟩
  | bind _ _ ih jh => obtain ⟨f⟩ := ih; obtain ⟨g⟩ := jh; exact ⟨fun x => M.bind (f x) (fun a => g (a,x))⟩

lemma persist (F : BimodalFrame) (V : Nat → F.W → Prop) (A : LaxForm) {w u : F.W}
    (r : F.ri w u) (h : bimodalEval F V A w) : bimodalEval F V A u := by
  induction A with
  | bot => exact fun v s => h v (F.ri_trans _ _ _ r s)
  | var n => exact fun v s => h v (F.ri_trans _ _ _ r s)
  | and A B ih jh => exact ⟨ih h.1, jh h.2⟩
  | or A B ih jh => exact h.elim (fun a => Or.inl (ih a)) (fun b => Or.inr (jh b))
  | imp A B => exact fun v s => h v (F.ri_trans _ _ _ r s)
  | lax A => exact fun v s => h v (F.ri_trans _ _ _ r s)

lemma fall (F : BimodalFrame) (V : Nat → F.W → Prop) (A : LaxForm) {w : F.W}
    (h : F.fallible w) : bimodalEval F V A w := by
  induction A generalizing w with
  | bot => exact fun v s => F.fallible_hered _ _ s h
  | var n => exact fun v s => Or.inr (F.fallible_hered _ _ s h)
  | and A B ih jh => exact ⟨ih h, jh h⟩
  | or A B ih jh => exact Or.inl (ih h)
  | imp A B ih jh => exact fun v s _ => jh (F.fallible_hered _ _ s h)
  | lax A ih => exact fun v s => ⟨v, F.rm_refl _, ih (F.fallible_hered _ _ s h)⟩

lemma bimSound (F : BimodalFrame) (V : Nat → F.W → Prop) {Γ A} (h : BindProv Γ A) :
    ∀ w, (∀ B ∈ Γ, bimodalEval F V B w) → bimodalEval F V A w := by
  induction h with
  | ax h => exact fun w c => c _ h
  | botE _ ih => exact fun w c => fall F V _ (ih w c w (F.ri_refl _))
  | andI _ _ ih jh => exact fun w c => ⟨ih w c, jh w c⟩
  | andEL _ ih => exact fun w c => (ih w c).1
  | andER _ ih => exact fun w c => (ih w c).2
  | orIL _ ih => exact fun w c => Or.inl (ih w c)
  | orIR _ ih => exact fun w c => Or.inr (ih w c)
  | orE _ _ _ ih jh kh =>
    intro w c
    rcases ih w c with a | b
    · exact jh w (by intro B hb; rcases List.mem_cons.mp hb with rfl | hb; exact a; exact c B hb)
    · exact kh w (by intro B hb; rcases List.mem_cons.mp hb with rfl | hb; exact b; exact c B hb)
  | impI _ ih =>
    intro w c v r a
    apply ih v
    intro B hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact a
    · exact persist F V _ r (c B hb)
  | impE _ _ ih jh => exact fun w c => ih w c w (F.ri_refl _) (jh w c)
  | ret _ ih => exact fun w c v r => ⟨v, F.rm_refl _, persist F V _ r (ih w c)⟩
  | bind _ _ ih jh =>
    intro w c v r
    obtain ⟨u, s, a⟩ := ih w c v r
    have cu : ∀ B ∈ _, bimodalEval F V B u := fun B hb => persist F V _ (F.ri_trans _ _ _ r (F.rm_sub_ri _ _ s)) (c B hb)
    obtain ⟨z, t, b⟩ := jh u (by intro B hb; rcases List.mem_cons.mp hb with rfl | hb; exact a; exact cu B hb) u (F.ri_refl _)
    exact ⟨z, F.rm_trans _ _ _ s t, b⟩

end OMA.P_mo_296211

namespace OMA.P_mo_296211

lemma splitMeet (H : LaxHeyting) (x a b y : H.Carrier)
    (ha : H.le (H.meet a x) y) (hb : H.le (H.meet b x) y)
    (hx : H.le x (H.join a b)) : H.le x y := by
  have hj := H.join_le a b (H.imp x y) ((H.imp_adj _ _ _).mp ha) ((H.imp_adj _ _ _).mp hb)
  exact H.le_trans _ _ _ (H.le_meet x x x (H.le_refl _) (H.le_refl _))
    ((H.imp_adj _ _ _).mpr (H.le_trans _ _ _ hx hj))

lemma algSound (H : LaxHeyting) (ρ : Nat → H.Carrier) {Γ A} (h : LaxProv Γ A) :
    ∀ c : H.Carrier, (∀ B ∈ Γ, H.le c (heytingEval H ρ B)) → H.le c (heytingEval H ρ A) := by
  induction h with
  | ax h => exact fun c hc => hc _ h
  | botE _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.bot_le _)
  | andI _ _ ih jh => exact fun c hc => H.le_meet _ _ _ (ih c hc) (jh c hc)
  | andEL _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.meet_le_left _ _)
  | andER _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.meet_le_right _ _)
  | orIL _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.le_join_left _ _)
  | orIR _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.le_join_right _ _)
  | orE _ _ _ ih jh kh =>
    intro c hc
    apply splitMeet H c _ _ _ _ _ (ih c hc)
    · apply jh
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact H.meet_le_left _ _
      · exact H.le_trans _ _ _ (H.meet_le_right _ _) (hc B hB)
    · apply kh
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact H.meet_le_left _ _
      · exact H.le_trans _ _ _ (H.meet_le_right _ _) (hc B hB)
  | impI _ ih =>
    intro c hc
    apply (H.imp_adj _ _ _).mp
    apply ih
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact H.meet_le_right _ _
    · exact H.le_trans _ _ _ (H.meet_le_left _ _) (hc B hB)
  | impE _ _ ih jh =>
    intro c hc
    exact H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl _) (jh c hc)) ((H.imp_adj _ _ _).mpr (ih c hc))
  | laxR _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.nuc_infl _)
  | laxM _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.nuc_idem _)
  | laxS _ ih => exact fun c hc => H.le_trans _ _ _ (ih c hc) (H.nuc_meet _ _)
  | laxMono _ _ ih jh =>
    intro c hc
    exact H.le_trans _ _ _ (jh c hc) (H.nuc_mono _ _ (ih _ (by simp; exact H.le_refl _)))

lemma collapse (H : LaxHeyting) (hb : IsBoolean H) (hn : H.le (H.nuc H.bot) H.bot)
    (a : H.Carrier) : H.nuc a = a := by
  apply H.le_antisymm _ _ _ (H.nuc_infl _)
  apply splitMeet H (H.nuc a) a (H.imp a H.bot) a (H.meet_le_left _ _) _ (H.le_trans _ _ _ (H.le_top _) (hb a))
  have hm : H.le (H.meet (H.imp a H.bot) a) H.bot := (H.imp_adj _ _ _).mpr (H.le_refl _)
  have h1 := H.le_meet (H.meet (H.imp a H.bot) (H.nuc a)) (H.nuc (H.imp a H.bot)) (H.nuc a)
    (H.le_trans _ _ _ (H.meet_le_left _ _) (H.nuc_infl _)) (H.meet_le_right _ _)
  exact H.le_trans _ _ _ h1 (H.le_trans _ _ _ (H.nuc_meet _ _) (H.le_trans _ _ _ (H.nuc_mono _ _ hm) (H.le_trans _ _ _ hn (H.bot_le _))))

end OMA.P_mo_296211

open OMA.P_mo_296211

theorem OMA.solution : type_of% @OMA.S_mo_296211.main := by
  refine ⟨fun Γ A => ⟨toBind, toLax⟩, fun M ρ Γ A h => compSound M ρ (toBind h),
    fun F V Γ A h => bimSound F V (toBind h), ⟨fun H ρ A h => algSound H ρ h H.top (by simp), collapse⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    have k := bimSound twoWorldFrame (fun _ _ => False) (toBind h) false (by simp)
    have hv : bimodalEval twoWorldFrame (fun _ _ => False) (LaxForm.lax (LaxForm.var 0)) false := by
      intro w hw
      exact ⟨true, Or.inr rfl, fall _ _ _ rfl⟩
    have bad := k false (Or.inl rfl) hv false (Or.inl rfl)
    simp [twoWorldFrame] at bad
  · intro h
    have k := bimSound twoWorldFrame (fun _ _ => False) (toBind h) false (by simp)
    have hv : bimodalEval twoWorldFrame (fun _ _ => False) (LaxForm.lax LaxForm.bot) false := by
      intro w hw
      exact ⟨true, Or.inr rfl, fall _ _ _ rfl⟩
    have bad := k false (Or.inl rfl) hv false (Or.inl rfl)
    simp [twoWorldFrame] at bad
  · trivial
  · exact ⟨Three.mid, by change Three.one ≠ Three.mid; decide⟩
  · intro h
    have k := algSound threeChainHeyting (fun _ => Three.mid) h Three.one (by
      intro B hB
      simp at hB
      subst B
      trivial)
    exact k
