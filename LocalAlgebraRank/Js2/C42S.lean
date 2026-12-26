import LocalAlgebraRank.Js2.C42

/-!
# `LocalAlgebraRank.Js2.C42S`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2.C42

theorem and_l {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_r {x y : Bool} (h : (x && y) = true) : y = true := by
  cases x with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem or_c {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

theorem or_l {x y : Bool} (h : x = true) : (x || y) = true := by rw [h]; rfl

theorem or_r {x y : Bool} (h : y = true) : (x || y) = true := by
  cases x with
  | false => exact h
  | true => rfl

theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n+1 => beq_self n

theorem ns {α : Type} {x : α} (h : (none : Option α) = some x) : False :=
  Bool.noConfusion (congrArg Option.isSome h)

theorem si {α : Type} {x y : α} (h : some x = some y) : x = y := congrArg (fun o => Option.getD o x) h

theorem tf {x : Bool} (h1 : x = true) (h2 : x = false) : False := Bool.noConfusion (h1.symm.trans h2)

theorem memN_cons {x z : Nat} {l : List Nat} : memN (x :: l) z = (Nat.beq x z || memN l z) := rfl

theorem memG_cons {g : G} {L : List G} {u z : Nat} :
    memG (g :: L) u z = ((Nat.beq g.1 u && memN g.2 z) || memG L u z) := rfl

theorem memN_rng : ∀ (n : Nat) {z : Nat}, z < n → memN (rng n) z = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, z, h => by
    show (Nat.beq n z || memN (rng n) z) = true
    cases Nat.lt_or_ge z n with
    | inl h' => exact or_r (memN_rng n h')
    | inr h' =>
      have e : n = z := Nat.le_antisymm h' (Nat.le_of_lt_succ h)
      rw [e, beq_self]; rfl

theorem memN_filt (p : Nat → Bool) : ∀ (l : List Nat) {z : Nat}, memN l z = true → p z = true →
    memN (filtN p l) z = true
  | [], _, h, _ => Bool.noConfusion h
  | x :: l, z, h, hp => by
    show memN (cond (p x) (x :: filtN p l) (filtN p l)) z = true
    cases or_c h with
    | inl e =>
      have e' : x = z := beq_eq e
      rw [e', hp]
      exact or_l (beq_self z)
    | inr e =>
      have ih := memN_filt p l e hp
      cases p x with
      | true => exact or_r ih
      | false => exact ih

theorem memN_rem (z : Nat) : ∀ (l : List Nat) {z' : Nat}, memN l z' = true → Nat.beq z' z = false →
    memN (remN z l) z' = true
  | [], _, h, _ => Bool.noConfusion h
  | x :: l, z', h, hz => by
    show memN (cond (Nat.beq x z) (remN z l) (x :: remN z l)) z' = true
    cases or_c h with
    | inl e =>
      have e' : x = z' := beq_eq e
      rw [e', hz]
      exact or_l (beq_self z')
    | inr e =>
      have ih := memN_rem z l e hz
      cases Nat.beq x z with
      | true => exact ih
      | false => exact or_r ih

theorem memG_gen (p : Nat → Nat → Bool) : ∀ (us : List Nat) {u z : Nat}, memN us u = true → z < 64 →
    p u z = true → memG (genG p us) u z = true
  | [], _, _, h, _, _ => Bool.noConfusion h
  | x :: us, u, z, h, hz, hp => by
    show ((Nat.beq x u && memN (filtN (p x) (rng 64)) z) || memG (genG p us) u z) = true
    cases or_c h with
    | inl e =>
      have e' : x = u := beq_eq e
      rw [e', beq_self]
      exact or_l (memN_filt (p u) (rng 64) (memN_rng 64 hz) hp)
    | inr e => exact or_r (memG_gen p us e hz hp)

theorem memG_rem (u z : Nat) : ∀ (L : List G) {u' z' : Nat}, memG L u' z' = true →
    (Nat.beq u' u && Nat.beq z' z) = false → memG (remG u z L) u' z' = true
  | [], _, _, h, _ => Bool.noConfusion h
  | (gu, gz) :: L, u', z', h, hne => by
    show memG (cond (Nat.beq gu u) ((gu, remN z gz) :: remG u z L) ((gu, gz) :: remG u z L)) u' z' = true
    have ih : memG L u' z' = true → memG (remG u z L) u' z' = true := fun e => memG_rem u z L e hne
    cases or_c h with
    | inl e =>
      have e1 : gu = u' := beq_eq (and_l e)
      have e2 : memN gz z' = true := and_r e
      cases eu : Nat.beq gu u with
      | false =>
        show ((Nat.beq gu u' && memN gz z') || memG (remG u z L) u' z') = true
        rw [e1, beq_self, e2]; rfl
      | true =>
        have e3 : u' = u := e1.symm.trans (beq_eq eu)
        have hz : Nat.beq z' z = false := by
          rw [e3, beq_self] at hne; exact hne
        show ((Nat.beq gu u' && memN (remN z gz) z') || memG (remG u z L) u' z') = true
        rw [e1, beq_self, memN_rem z gz e2 hz]; rfl
    | inr e =>
      have h2 := ih e
      cases Nat.beq gu u with
      | true => exact or_r h2
      | false => exact or_r h2

theorem memG_filtC (u z : Nat) : ∀ (R : List G) {v zz : Nat}, memG R v zz = true →
    compat u z v zz = true → memG (filtC u z R) v zz = true
  | [], _, _, h, _ => Bool.noConfusion h
  | (gv, gz) :: R, v, zz, h, hc => by
    show ((Nat.beq gv v && memN (filtN (fun zz => compat u z gv zz) gz) zz) || memG (filtC u z R) v zz) = true
    cases or_c h with
    | inl e =>
      have e1 : gv = v := beq_eq (and_l e)
      have e2 : memN gz zz = true := and_r e
      rw [e1, beq_self]
      exact or_l (memN_filt (fun zz => compat u z v zz) gz e2 hc)
    | inr e => exact or_r (memG_filtC u z R e hc)

theorem noneR_sound (u z v : Nat) : ∀ (zs : List Nat) {zz : Nat}, noneR u z v zs = true → memN zs zz = true →
    compat u z v zz = false
  | [], _, _, h => Bool.noConfusion h
  | x :: zs, zz, h, hm => by
    have h1 : (!(compat u z v x)) = true := and_l h
    have h2 : noneR u z v zs = true := and_r h
    cases or_c hm with
    | inl e =>
      rw [← beq_eq e]
      cases e' : compat u z v x with
      | false => rfl
      | true => rw [e'] at h1; exact Bool.noConfusion h1
    | inr e => exact noneR_sound u z v zs h2 e

theorem noneL_sound (v zz u : Nat) : ∀ (zs : List Nat) {z : Nat}, noneL v zz u zs = true → memN zs z = true →
    compat u z v zz = false
  | [], _, _, h => Bool.noConfusion h
  | x :: zs, z, h, hm => by
    have h1 : (!(compat u x v zz)) = true := and_l h
    have h2 : noneL v zz u zs = true := and_r h
    cases or_c hm with
    | inl e =>
      rw [← beq_eq e]
      cases e' : compat u x v zz with
      | false => rfl
      | true => rw [e'] at h1; exact Bool.noConfusion h1
    | inr e => exact noneL_sound v zz u zs h2 e

theorem killL_sound (u z f : Nat) : ∀ (R : List G) {v zz : Nat}, killL R u z f = true → memG R v zz = true →
    compat u z v zz = true → Nat.beq (par f v) 0 = true
  | [], _, _, _, h, _ => Bool.noConfusion h
  | (gv, gz) :: R, v, zz, hk, hm, hc => by
    have h1 : (Nat.beq (par f gv) 0 || noneR u z gv gz) = true := and_l hk
    have h2 : killL R u z f = true := and_r hk
    cases or_c hm with
    | inl e =>
      have e1 : gv = v := beq_eq (and_l e)
      have e2 : memN gz zz = true := and_r e
      rw [e1] at h1
      cases or_c h1 with
      | inl e3 => exact e3
      | inr e3 => exact absurd (noneR_sound u z v gz e3 e2) (fun e4 => tf hc e4)
    | inr e => exact killL_sound u z f R h2 e hc

theorem killR_sound (v zz f : Nat) : ∀ (L : List G) {u z : Nat}, killR L v zz f = true → memG L u z = true →
    compat u z v zz = true → Nat.beq (par f u) 0 = true
  | [], _, _, _, h, _ => Bool.noConfusion h
  | (gu, gz) :: L, u, z, hk, hm, hc => by
    have h1 : (Nat.beq (par f gu) 0 || noneL v zz gu gz) = true := and_l hk
    have h2 : killR L v zz f = true := and_r hk
    cases or_c hm with
    | inl e =>
      have e1 : gu = u := beq_eq (and_l e)
      have e2 : memN gz z = true := and_r e
      rw [e1] at h1
      cases or_c h1 with
      | inl e3 => exact e3
      | inr e3 => exact absurd (noneL_sound v zz u gz e3 e2) (fun e4 => tf hc e4)
    | inr e => exact killR_sound v zz f L h2 e hc

theorem isNil_mem : ∀ {l : List Nat} {z : Nat}, isNil l = true → memN l z = true → False
  | [], _, _, h => Bool.noConfusion h
  | _ :: _, _, h, _ => Bool.noConfusion h

theorem perpG_sound (f : Nat) : ∀ (L : List G) {u z : Nat}, perpG L f = true → memG L u z = true →
    Nat.beq (par f u) 0 = true
  | [], _, _, _, h => Bool.noConfusion h
  | (gu, gz) :: L, u, z, hp, hm => by
    have h1 : (Nat.beq (par f gu) 0 || isNil gz) = true := and_l hp
    have h2 : perpG L f = true := and_r hp
    cases or_c hm with
    | inl e =>
      have e1 : gu = u := beq_eq (and_l e)
      have e2 : memN gz z = true := and_r e
      cases or_c h1 with
      | inl e3 => rw [← e1]; exact e3
      | inr e3 => exact (isNil_mem e3 e2).elim
    | inr e => exact perpG_sound f L h2 e

structure PN where
  uc : Fin 6 → Nat
  zc : Fin 6 → Nat
  vc : Fin 6 → Nat
  zd : Fin 6 → Nat
  k0 : Fin 6
  l0 : Fin 6

structure Good (P : PN) : Prop where
  hc : ∀ k l, compat (P.uc k) (P.zc k) (P.vc l) (P.zd l) = true
  hu : ∀ f, okF f = true → ∃ k, Nat.beq (par f (P.uc k)) 0 = false
  hv : ∀ f, okF f = true → ∃ l, Nat.beq (par f (P.vc l)) 0 = false

def Inv (P : PN) (L R : List G) : Prop :=
  (∀ k, memG L (P.uc k) (P.zc k) = true) ∧ (∀ l, memG R (P.vc l) (P.zd l) = true)

section
variable {P : PN}

theorem stepOK_sound (H : Good P) {s : Step} {L R L' R' : List G} (hI : Inv P L R)
    (hs : stepOK s L R = some (L', R')) : Inv P L' R' := by
  cases s with
  | kl u z f =>
    cases e : (okF f && killL R u z f) with
    | false =>
      have h : stepOK (Step.kl u z f) L R = none := by
        show cond (okF f && killL R u z f) (some (remG u z L, R)) none = none
        rw [e]; rfl
      rw [h] at hs; exact (ns hs).elim
    | true =>
      have h : stepOK (Step.kl u z f) L R = some (remG u z L, R) := by
        show cond (okF f && killL R u z f) (some (remG u z L, R)) none = _
        rw [e]; rfl
      rw [h] at hs
      have hs' : (remG u z L, R) = (L', R') := si hs
      have eL : remG u z L = L' := congrArg Prod.fst hs'
      have eR : R = R' := congrArg Prod.snd hs'
      rw [← eL, ← eR]
      refine ⟨fun k => memG_rem u z L (hI.1 k) ?_, hI.2⟩
      cases e2 : (Nat.beq (P.uc k) u && Nat.beq (P.zc k) z) with
      | false => rfl
      | true =>
        exfalso
        have eu : P.uc k = u := beq_eq (and_l e2)
        have ez : P.zc k = z := beq_eq (and_r e2)
        obtain ⟨l, hl⟩ := H.hv f (and_l e)
        have hc := H.hc k l
        rw [eu, ez] at hc
        exact tf (killL_sound u z f R (and_r e) (hI.2 l) hc) hl
  | kr v zz f =>
    cases e : (okF f && killR L v zz f) with
    | false =>
      have h : stepOK (Step.kr v zz f) L R = none := by
        show cond (okF f && killR L v zz f) (some (L, remG v zz R)) none = none
        rw [e]; rfl
      rw [h] at hs; exact (ns hs).elim
    | true =>
      have h : stepOK (Step.kr v zz f) L R = some (L, remG v zz R) := by
        show cond (okF f && killR L v zz f) (some (L, remG v zz R)) none = _
        rw [e]; rfl
      rw [h] at hs
      have hs' : (L, remG v zz R) = (L', R') := si hs
      have eL : L = L' := congrArg Prod.fst hs'
      have eR : remG v zz R = R' := congrArg Prod.snd hs'
      rw [← eL, ← eR]
      refine ⟨hI.1, fun l => memG_rem v zz R (hI.2 l) ?_⟩
      cases e2 : (Nat.beq (P.vc l) v && Nat.beq (P.zd l) zz) with
      | false => rfl
      | true =>
        exfalso
        have ev : P.vc l = v := beq_eq (and_l e2)
        have ez : P.zd l = zz := beq_eq (and_r e2)
        obtain ⟨k, hk⟩ := H.hu f (and_l e)
        have hc := H.hc k l
        rw [ev, ez] at hc
        exact tf (killR_sound v zz f L (and_r e) (hI.1 k) hc) hk

theorem exec_sound (H : Good P) : ∀ (ss : List Step) {L R L' R' : List G}, Inv P L R →
    exec ss L R = some (L', R') → Inv P L' R'
  | [], L, R, L', R', hI, h => by
    have hs' : (L, R) = (L', R') := si h
    have eL : L = L' := congrArg Prod.fst hs'
    have eR : R = R' := congrArg Prod.snd hs'
    rw [← eL, ← eR]
    exact hI
  | s :: ss, L, R, L', R', hI, h => by
    have e0 : exec (s :: ss) L R = Option.casesOn (motive := fun _ => Option (List G × List G)) (stepOK s L R)
        none (fun p => exec ss p.1 p.2) := rfl
    rw [e0] at h
    cases e : stepOK s L R with
    | none => rw [e] at h; exact (ns h).elim
    | some p =>
      rw [e] at h
      have hI' : Inv P p.1 p.2 := stepOK_sound H hI e
      exact exec_sound H ss hI' h

theorem tmOK_sound (H : Good P) {t : Tm} {L R : List G} (hI : Inv P L R) (h : tmOK t L R = true) : False := by
  cases t with
  | tl f =>
    have h' : (okF f && perpG L f) = true := h
    obtain ⟨k, hk⟩ := H.hu f (and_l h')
    exact tf (perpG_sound f L (and_r h') (hI.1 k)) hk
  | tr f =>
    have h' : (okF f && perpG R f) = true := h
    obtain ⟨l, hl⟩ := H.hv f (and_l h')
    exact tf (perpG_sound f R (and_r h') (hI.2 l)) hl

theorem runOK_sound (H : Good P) {r : Run} {L R : List G} (hI : Inv P L R) (h : runOK r L R = true) : False := by
  have e0 : runOK r L R = Option.casesOn (motive := fun _ => Bool) (exec r.ss L R) false
      (fun p => tmOK r.t p.1 p.2) := rfl
  rw [e0] at h
  cases e : exec r.ss L R with
  | none => rw [e] at h; exact Bool.noConfusion h
  | some p =>
    rw [e] at h
    exact tmOK_sound H (exec_sound H r.ss hI e) h

theorem inv_filtC {L R : List G} (H : Good P) (hI : Inv P L R) {k : Fin 6} :
    Inv P L (filtC (P.uc k) (P.zc k) R) :=
  ⟨hI.1, fun l => memG_filtC (P.uc k) (P.zc k) R (hI.2 l) (H.hc k l)⟩

theorem brZ_sound (H : Good P) {L R : List G} (hI : Inv P L R) (k : Fin 6) :
    ∀ (zs : List Nat) {rs rs' : List Run}, brZ L R (P.uc k) zs rs = some rs' → memN zs (P.zc k) = true → False
  | [], _, _, _, hm => Bool.noConfusion hm
  | z :: zs, rs, rs', h, hm => by
    cases rs with
    | nil => exact ns h
    | cons r rs1 =>
      have e0 : brZ L R (P.uc k) (z :: zs) (r :: rs1)
          = cond (runOK r L (filtC (P.uc k) z R)) (brZ L R (P.uc k) zs rs1) none := rfl
      rw [e0] at h
      cases er : runOK r L (filtC (P.uc k) z R) with
      | false => rw [er] at h; exact ns h
      | true =>
        rw [er] at h
        cases or_c hm with
        | inl e =>
          have ez : z = P.zc k := beq_eq e
          rw [ez] at er
          exact runOK_sound H (inv_filtC H hI) er
        | inr e => exact brZ_sound H hI k zs h e

theorem brG_sound (H : Good P) {L R : List G} (hI : Inv P L R) (ψ : Nat) (k : Fin 6)
    (hψ : Nat.beq (par ψ (P.uc k)) 0 = false) :
    ∀ (gs : List G) {rs rs' : List Run}, brG L R ψ gs rs = some rs' → memG gs (P.uc k) (P.zc k) = true → False
  | [], _, _, _, hm => Bool.noConfusion hm
  | (gu, gz) :: gs, rs, rs', h, hm => by
    have e0 : brG L R ψ ((gu, gz) :: gs) rs = cond (Nat.beq (par ψ gu) 0) (brG L R ψ gs rs)
        (Option.casesOn (motive := fun _ => Option (List Run)) (brZ L R gu gz rs) none
          (fun rs1 => brG L R ψ gs rs1)) := rfl
    rw [e0] at h
    cases ep : Nat.beq (par ψ gu) 0 with
    | true =>
      rw [ep] at h
      cases or_c hm with
      | inl e =>
        have e1 : gu = P.uc k := beq_eq (and_l e)
        rw [e1] at ep
        exact tf ep hψ
      | inr e => exact brG_sound H hI ψ k hψ gs h e
    | false =>
      rw [ep] at h
      cases eb : brZ L R gu gz rs with
      | none => rw [eb] at h; exact ns h
      | some rs1 =>
        rw [eb] at h
        cases or_c hm with
        | inl e =>
          have e1 : gu = P.uc k := beq_eq (and_l e)
          have e2 : memN gz (P.zc k) = true := and_r e
          rw [e1] at eb
          exact brZ_sound H hI k gz eb e2
        | inr e => exact brG_sound H hI ψ k hψ gs h e

theorem tailOK_sound (H : Good P) {t : Tail} {L R : List G} (hI : Inv P L R) (h : tailOK t L R = true) :
    False := by
  cases t with
  | fin tm => exact tmOK_sound H hI h
  | split ψ rs =>
    have h' : (okF ψ && Option.casesOn (motive := fun _ => Bool) (brG L R ψ L rs) false
        (fun rs' => tailOK.isNilR rs')) = true := h
    obtain ⟨k, hk⟩ := H.hu ψ (and_l h')
    have h2 := and_r h'
    cases eb : brG L R ψ L rs with
    | none => rw [eb] at h2; exact Bool.noConfusion h2
    | some rs' => exact brG_sound H hI ψ k hk L eb (hI.1 k)

end

structure Place (P : PN) : Prop where
  good : Good P
  bu : ∀ k, P.uc k < 64
  bz : ∀ k, P.zc k < 64
  bv : ∀ l, P.vc l < 64
  bd : ∀ l, P.zd l < 64
  hk0 : P.uc P.k0 = 1
  hl0 : P.vc P.l0 = 1

theorem inv_init {P : PN} (H : Place P) : Inv P (initL (P.zd P.l0)) (initR (P.zc P.k0)) := by
  refine ⟨fun k => ?_, fun l => ?_⟩
  · have hc := H.good.hc k P.l0
    rw [H.hl0] at hc
    exact memG_gen (fun u z => compat u z 1 (P.zd P.l0)) (rng 64) (memN_rng 64 (H.bu k)) (H.bz k) hc
  · have hc := H.good.hc P.k0 l
    rw [H.hk0] at hc
    exact memG_gen (fun v zz => compat 1 (P.zc P.k0) v zz) (rng 64) (memN_rng 64 (H.bv l)) (H.bd l) hc

theorem chkPair_sound {a b : Nat} {c : PCert} (h : chkPair a b c = true) {P : PN} (H : Place P)
    (ha : P.zc P.k0 = a) (hb : P.zd P.l0 = b) : False := by
  have hI := inv_init H
  rw [ha, hb] at hI
  have e0 : chkPair a b c = Option.casesOn (motive := fun _ => Bool) (exec c.pre (initL b) (initR a)) false
      (fun p => tailOK c.tail p.1 p.2) := rfl
  rw [e0] at h
  cases e : exec c.pre (initL b) (initR a) with
  | none => rw [e] at h; exact Bool.noConfusion h
  | some p =>
    rw [e] at h
    exact tailOK_sound H.good (exec_sound H.good c.pre hI e) h

noncomputable def memP (l : List (Nat × Nat × PCert)) (a b : Nat) : Bool :=
  List.rec false (fun x _ ih => (Nat.beq x.1 a && Nat.beq x.2.1 b) || ih) l

theorem allCerts_mem : ∀ (l : List (Nat × Nat × PCert)) {a b : Nat}, allCerts l = true → memP l a b = true →
    ∃ c, chkPair a b c = true
  | [], _, _, _, h => Bool.noConfusion h
  | (x, y, c) :: l, a, b, h, hm => by
    have h1 : chkPair x y c = true := and_l h
    have h2 : allCerts l = true := and_r h
    cases or_c hm with
    | inl e =>
      rw [← beq_eq (and_l e), ← beq_eq (and_r e)]
      exact ⟨c, h1⟩
    | inr e => exact allCerts_mem l h2 e

def allLT : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && allLT n p

theorem allLT_sound : ∀ (n : Nat) {p : Nat → Bool}, allLT n p = true → ∀ k, k < n → p k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n+1, p, h, k, hk => by
    have h1 : p n = true := and_l h
    have h2 : allLT n p = true := and_r h
    cases Nat.lt_or_ge k n with
    | inl h' => exact allLT_sound n h2 k h'
    | inr h' =>
      have e : n = k := Nat.le_antisymm h' (Nat.le_of_lt_succ hk)
      rw [← e]; exact h1

def commChk : Bool :=
  allLT 64 (fun x => allLT 64 (fun y => Nat.beq (mulN x y) (mulN y x) && Nat.beq (xr x y) (xr y x)))

theorem commChk_ok : commChk = true := by decide +kernel

theorem or_swap (A B C D : Bool) : (A || (B || (C || D))) = (A || (C || (B || D))) := by
  cases A <;> cases B <;> cases C <;> rfl

theorem compat_swap {u z v zz : Nat} (hu : u < 64) (hz : z < 64) (hv : v < 64) (hzz : zz < 64) :
    compat u z v zz = compat v zz u z := by
  have e1 : mulN u v = mulN v u := beq_eq (and_l (allLT_sound 64 (allLT_sound 64 commChk_ok u hu) v hv))
  have e2 : xr z zz = xr zz z := beq_eq (and_r (allLT_sound 64 (allLT_sound 64 commChk_ok z hz) zz hzz))
  show sp2 (mulN u v) z zz = sp2 (mulN v u) zz z
  rw [e1]
  show (Nat.beq (mulN v u) 0 || (Nat.beq (mulN v u) z || (Nat.beq (mulN v u) zz || Nat.beq (mulN v u) (xr z zz))))
    = (Nat.beq (mulN v u) 0 || (Nat.beq (mulN v u) zz || (Nat.beq (mulN v u) z || Nat.beq (mulN v u) (xr zz z))))
  rw [e2]
  exact or_swap _ _ _ _

def PN.swap (P : PN) : PN := ⟨P.vc, P.zd, P.uc, P.zc, P.l0, P.k0⟩

theorem place_swap {P : PN} (H : Place P) : Place P.swap :=
  ⟨⟨fun k l => (compat_swap (H.bv k) (H.bd k) (H.bu l) (H.bz l)).trans (H.good.hc l k), H.good.hv, H.good.hu⟩,
    H.bv, H.bd, H.bu, H.bz, H.hl0, H.hk0⟩

theorem noPlace_of (l : List (Nat × Nat × PCert)) (hall : allCerts l = true)
    (hcov : allLT 64 (fun a => allLT 64 (fun b => !(sp2 1 a b) || memP l a b || memP l b a)) = true)
    {P : PN} (H : Place P) : False := by
  have hc := H.good.hc P.k0 P.l0
  rw [H.hk0, H.hl0] at hc
  have hs : sp2 1 (P.zc P.k0) (P.zd P.l0) = true := hc
  have h := allLT_sound 64 (allLT_sound 64 hcov _ (H.bz P.k0)) _ (H.bd P.l0)
  rw [hs] at h
  cases or_c h with
  | inl e =>
    obtain ⟨c, hc'⟩ := allCerts_mem l hall e
    exact chkPair_sound hc' H rfl rfl
  | inr e =>
    obtain ⟨c, hc'⟩ := allCerts_mem l hall e
    exact chkPair_sound hc' (place_swap H) rfl rfl

end LocalAlgebraRank.Js2.C42
