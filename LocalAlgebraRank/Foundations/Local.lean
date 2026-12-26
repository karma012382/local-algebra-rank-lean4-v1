import LocalAlgebraRank.Foundations.Rank

/-!
# `LocalAlgebraRank.Foundations.Local`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Foundations

section
variable {F : Type} [Add F] [Mul F] [∀ n, OfNat F n]

theorem nondeg_of_runit {n : Nat} {f : (Fin n → F) → (Fin n → F) → Fin n → F} (e : Fin n → F)
    (he : ∀ x k, f x e k = x k) {c : Nat} (π : Fin c → Fin n → F) :
    ∀ x, (∀ i, mv π x i = 0) → (∀ y k, f x y k = 0) → ∀ l, x l = 0 :=
  fun x _ hx l => by rw [← he x l]; exact hx e l

end

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

def idM (n : Nat) : Fin n → Fin n → F := fun i j => ev j i

theorem mv_id {n : Nat} (x : Fin n → F) (i : Fin n) : mv (idM n) x i = x i := by
  rw [ev_expand x i]
  exact sum_congr (fun _ => CRing.mul_comm _ _)

theorem mv_lin {a b q : Nat} (M : Fin a → Fin b → F) (c : Fin q → F) (z : Fin q → Fin b → F) (i : Fin a) :
    mv M (fun l => ∑ t, c t * z t l) i = ∑ t, c t * mv M (z t) i := dot_lin _ _ _

theorem descent_aux {N m p c r0 : Nat} {f : (Fin N → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r0) (π : Fin c → Fin N → F)
    (hnd : ∀ x : Fin N → F, (∀ i, mv π x i = 0) → (∀ y k, f x y k = 0) → ∀ l, x l = 0) :
    ∀ (j : Nat) (E : Fin N → Fin (c + j) → F) (s : Nat),
      BilinRankLE (fun z y => f (mv E z) y) s →
      (∀ z, (∀ l, mv E z l = 0) → ∀ i, z i = 0) →
      (∀ w : Fin c → F, ∃ z, ∀ i, mv π (mv E z) i = w i) →
      ∃ (s' : Nat) (E' : Fin N → Fin c → F), s' + j ≤ s ∧
        (∀ z i, mv π (mv E' z) i = z i) ∧ BilinRankLE (fun z y => f (mv E' z) y) s'
  | 0, E, s, hg, _, hsurj => by

    have h1 : ∀ i : Fin c, ∃ z : Fin (c+0) → F, ∀ l, mv π (mv E z) l = ev i l := fun i => hsurj (ev i)
    obtain ⟨Z, hZ⟩ := fin_choice h1
    let B : Fin (c+0) → Fin c → F := fun a i => Z i a
    have hB : ∀ (z : Fin c → F) (n' : Fin N), mv (mm E B) z n' = mv E (fun a => ∑ i, z i * Z i a) n' := by
      intro z n'
      rw [mv_mm]
      exact mv_congr E (fun a => (dot_comm _ _)) n'
    refine ⟨s, mm E B, Nat.le_refl _, fun z l => ?_, ?_⟩
    · rw [mv_congr π (hB z) l]
      have h2 : ∀ n', mv E (fun a => ∑ i, z i * Z i a) n' = ∑ i, z i * mv E (Z i) n' :=
        fun n' => mv_lin E z Z n'
      rw [mv_congr π h2 l, mv_lin π z (fun i => mv E (Z i)) l]
      rw [ev_expand z l]
      exact sum_congr (fun i => by rw [hZ i l])
    · refine rank_congr (fun z y k => ?_) (rank_left B hg)
      exact rank_ext hf (fun n' => (mv_mm E B z n').symm) (fun _ => rfl) k
  | j+1, E, s, hg, hinj, hsurj => by

    obtain ⟨x0, ⟨a0, ha0⟩, hx0⟩ := exists_kernel (fun i => mvT E (π i))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.succ_le_succ (Nat.le_add_right c j)))
    have hπx0 : ∀ i, mv π (mv E x0) i = 0 := fun i => by
      show dot (π i) (mv E x0) = 0
      rw [dot_mv]; exact hx0 i

    obtain ⟨u, v, w, hd⟩ := hg
    have ht0 : ∃ t0, dot (u t0) x0 ≠ 0 := by
      cases fin_em (fun t => dot (u t) x0 = 0) with
      | inr h => obtain ⟨t, ht⟩ := h; exact ⟨t, ht⟩
      | inl h =>
        exfalso
        have hz : ∀ y k, f (mv E x0) y k = 0 := fun y k => by
          have e : f (mv E x0) y k = ∑ t, dot (u t) x0 * dot (v t) y * w t k := hd x0 y k
          rw [e]
          exact sum_eq_zero (fun t => by rw [h t, rzero_mul, rzero_mul])
        have hx := hnd _ hπx0 hz
        exact ha0 (hinj x0 hx a0)
    obtain ⟨t0, ht0⟩ := ht0
    cases s with
    | zero => exact t0.elim0
    | succ s0 =>
      have hpiv : ∃ c', u t0 c' ≠ 0 := by
        cases fin_em (fun a => u t0 a = 0) with
        | inr h => obtain ⟨a, ha⟩ := h; exact ⟨a, ha⟩
        | inl h => exact absurd (dot_zero_of_left h) ht0
      obtain ⟨c', hc'⟩ := hpiv
      let P := kerP (u t0) c'

      have hg' : BilinRankLE (fun z y => f (mv (mm E P) z) y) s0 := by
        refine rank_congr (fun z y k => ?_) (subst_left hd t0 c' hc')
        exact rank_ext hf (fun n' => (mv_mm E P z n').symm) (fun _ => rfl) k
      have hinj' : ∀ z, (∀ l, mv (mm E P) z l = 0) → ∀ i, z i = 0 := by
        intro z hz
        apply kerP_inj (u t0) c' z
        apply hinj
        intro l; rw [← mv_mm]; exact hz l
      have hsurj' : ∀ w' : Fin c → F, ∃ z, ∀ i, mv π (mv (mm E P) z) i = w' i := by
        intro w'
        obtain ⟨z, hz⟩ := hsurj w'
        let lam := dot (u t0) z * FieldOps.inv (dot (u t0) x0)
        let z1 : Fin (c + j + 1) → F := fun a => z a - lam * x0 a
        have hz1 : dot (u t0) z1 = 0 := by
          show dot (u t0) (fun a => z a - lam * x0 a) = 0
          rw [dot_sub_right, dot_smul_right, CRing.mul_assoc, finv_mul ht0, rmul_one, rsub_self]
        have hEz1 : ∀ i, mv π (mv E z1) i = w' i := by
          intro i
          have e1 : ∀ l, mv E z1 l = mv E z l - lam * mv E x0 l := fun l => by
            show mv E (fun a => z a - lam * x0 a) l = _
            rw [mv_sub, mv_smul]
          rw [mv_congr π e1 i, mv_sub, mv_smul, hπx0 i, rmul_zero, CRing.sub_eq, rneg_zero, radd_zero]
          exact hz i
        refine ⟨fun a => z1 (skip c' a), fun i => ?_⟩
        have e2 : ∀ l, mv (mm E P) (fun a => z1 (skip c' a)) l = mv E z1 l := fun l => by
          rw [mv_mm]
          exact mv_congr E (fun b => kerP_surj hc' hz1 b) l
        rw [mv_congr π e2 i]
        exact hEz1 i
      obtain ⟨s', E', hs', hπE', hg''⟩ := descent_aux hf π hnd j (mm E P) s0 hg' hinj' hsurj'
      exact ⟨s', E', Nat.succ_le_succ hs', hπE', hg''⟩

def idC (N M : Nat) : Fin N → Fin M → F := fun i l => if i.val = l.val then 1 else 0

theorem mv_idC {N M : Nat} (h : N = M) (z : Fin M → F) (i : Fin N) :
    mv (idC N M) z i = z ⟨i.val, h ▸ i.isLt⟩ := by
  show ∑ l, (if i.val = l.val then 1 else 0) * z l = _
  rw [sum_single ⟨i.val, h ▸ i.isLt⟩ _ (fun l hl => by
    have e : ¬ (i.val = l.val) := fun e => hl (Fin.ext e.symm)
    rw [ite_eq_right e, rzero_mul])]
  show (if i.val = i.val then (1 : F) else 0) * _ = _
  rw [ite_eq_left rfl, CRing.one_mul]

theorem descent {N c j m p r : Nat} (hN : N = c + j) {f : (Fin N → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) (π : Fin c → Fin N → F)
    (hsurj : ∀ w : Fin c → F, ∃ x, ∀ i, mv π x i = w i)
    (hnd : ∀ x, (∀ i, mv π x i = 0) → (∀ y k, f x y k = 0) → ∀ l, x l = 0) :
    ∃ (s : Nat) (E : Fin N → Fin c → F), s + j ≤ r ∧ (∀ z i, mv π (mv E z) i = z i) ∧
      BilinRankLE (fun z y => f (mv E z) y) s := by
  refine descent_aux hf π hnd j (idC N (c + j)) r (rank_left _ hf) ?_ ?_
  · intro z hz l
    have h1 := hz ⟨l.val, hN.symm ▸ l.isLt⟩
    rw [mv_idC hN] at h1
    exact h1
  · intro w
    obtain ⟨x, hx⟩ := hsurj w
    refine ⟨fun l => x ⟨l.val, hN.symm ▸ l.isLt⟩, fun i => ?_⟩
    rw [mv_congr π (fun n' => mv_idC hN _ n') i]
    exact hx i

theorem rank_ge_of_units {N c j m p r : Nat} (hN : N = c + j) {f : (Fin N → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) (π : Fin c → Fin N → F)
    (hsurj : ∀ w : Fin c → F, ∃ x, ∀ i, mv π x i = w i)
    (hnd : ∀ x, (∀ i, mv π x i = 0) → (∀ y k, f x y k = 0) → ∀ l, x l = 0)
    (hunit : ∀ a, (∀ i, mv π a i = 1) → ∀ y, (∀ k, f a y k = 0) → ∀ l, y l = 0) :
    m + j ≤ r := by
  obtain ⟨s, E, hs, hπE, hg⟩ := descent hN hf π hsurj hnd
  have hm : m ≤ s := rank_ge_of_inj hg (fun _ => 1) (fun y hy l =>
    hunit (mv E (fun _ => 1)) (fun i => hπE _ i) y hy l)
  exact Nat.le_trans (Nat.add_le_add_right hm j) hs

end

end LocalAlgebraRank.Foundations
