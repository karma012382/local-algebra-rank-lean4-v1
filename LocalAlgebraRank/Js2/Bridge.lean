import LocalAlgebraRank.Js2.Defs
import LocalAlgebraRank.NilPeel.Peel

/-!
# `LocalAlgebraRank.Js2.Bridge`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2

section
variable {K : Type} [Field' K]

instance instFieldOpsJ : LocalAlgebraRank.Foundations.FieldOps K := ⟨Field'.inv, Field'.isZ⟩

theorem natF_succ : ∀ n : Nat, (OfNat.ofNat (n+1) : K) = OfNat.ofNat n + 1
  | 0 => (Field'.zero_add _).symm
  | _+1 => rfl

instance instCRingJ : LocalAlgebraRank.Foundations.CRing K where
  add_comm := Field'.add_comm
  add_assoc := Field'.add_assoc
  zero_add := Field'.zero_add
  neg_add := Field'.neg_add
  sub_eq := Field'.sub_eq
  mul_comm := Field'.mul_comm
  mul_assoc := Field'.mul_assoc
  one_mul := Field'.one_mul
  add_mul := Field'.add_mul
  nat_succ := natF_succ

instance instFldJ : LocalAlgebraRank.Foundations.Fld K where
  isZ_true := Field'.isZ_true
  mul_inv := Field'.mul_inv
  one_ne_zero := Field'.one_ne_zero

theorem fsum_eq : ∀ {n : Nat} (f : Fin n → K), fsum f = LocalAlgebraRank.Foundations.sum f
  | 0, _ => rfl
  | n+1, f => by
    show f ⟨0, Nat.succ_pos n⟩ + fsum (fun i => f i.succ) = f ⟨0, Nat.succ_pos n⟩ + LocalAlgebraRank.Foundations.sum (fun i => f i.succ)
    rw [fsum_eq (fun i => f i.succ)]

theorem dot_eq {n : Nat} (u x : Fin n → K) : dot u x = LocalAlgebraRank.Foundations.dot u x := fsum_eq _

theorem mulJ_eq (s : Nat) (x y : Fin (s+2) → K) (k : Fin (s+2)) :
    mulJ K s x y k = LocalAlgebraRank.Foundations.bil (jT K s) x y k := by
  show fsum (fun i => fsum (fun j => x i * y j * jT K s i j k)) = LocalAlgebraRank.Foundations.sum (fun i => LocalAlgebraRank.Foundations.sum (fun j => x i * y j * jT K s i j k))
  rw [fsum_eq]
  exact LocalAlgebraRank.Foundations.sum_congr (fun i => fsum_eq _)

theorem rank_iff {n : Nat} (μ : (Fin n → K) → (Fin n → K) → Fin n → K) (r : Nat) :
    BilinRankLE μ r ↔ LocalAlgebraRank.Foundations.BilinRankLE μ r := by
  constructor
  · intro ⟨u, v, w, h⟩
    refine ⟨u, v, w, fun x y k => ?_⟩
    rw [h x y k, fsum_eq]
    exact LocalAlgebraRank.Foundations.sum_congr (fun t => by rw [dot_eq, dot_eq])
  · intro ⟨u, v, w, h⟩
    refine ⟨u, v, w, fun x y k => ?_⟩
    rw [h x y k, fsum_eq]
    exact LocalAlgebraRank.Foundations.sum_congr (fun t => by rw [dot_eq, dot_eq])

theorem rankJ_iff (s r : Nat) : BilinRankLE (mulJ K s) r ↔ LocalAlgebraRank.Foundations.BilinRankLE (LocalAlgebraRank.Foundations.bil (jT K s)) r := by
  refine (rank_iff _ r).trans ⟨fun h => LocalAlgebraRank.Foundations.rank_congr (fun x y k => mulJ_eq s x y k) h,
    fun h => LocalAlgebraRank.Foundations.rank_congr (fun x y k => (mulJ_eq s x y k).symm) h⟩

end

end LocalAlgebraRank.Js2
