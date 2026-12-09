import CmPeriodsRidout.Binomial
import QuadraticPi.EllipticOriginQuarticArithmetic

noncomputable section
namespace CmPeriodsRidout

open scoped BigOperators
open QuadraticPi EllipticOriginQuarticArithmetic

/-- The integer lcm for each truncated logarithm. -/
abbrev logLCM {m : ℕ} (T : Fin m → ℕ) (i : Fin m) : ℕ := Nat.lcmUpto (T i - 1)

open Polynomial in
private def integralLog (A B a : ℤ) (T : ℕ) : Polynomial ℤ :=
  Classical.choose (EllipticOriginLocal.ellipticLog_trunc_lcm_cleared A B a T)

open Polynomial in
private theorem map_integralLog (A B a : ℤ) (T : ℕ) :
    (integralLog A B a T).map (Int.castRingHom ℂ) =
      C (Nat.lcmUpto (T - 1) : ℂ) * logTrunc A B a T := by
  have h := Classical.choose_spec (EllipticOriginLocal.ellipticLog_trunc_lcm_cleared A B a T)
  have hh := congrArg (Polynomial.map (algebraMap ℚ ℂ)) h
  simpa [integralLog, logTrunc, Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] using hh

abbrev Order (d : ℕ) := ↥(quadraticOrder d)
abbrev orderCast (d : ℕ) : Order d →+* ℂ := (quadraticOrder d).subtype

open Polynomial in
def originBase (A B a : ℤ) (d S : ℕ) (k b : ℕ) : Polynomial (Order d) :=
  ((PowerSeries.trunc S (EllipticOriginLocal.localU A B a)).map
    (Int.castRingHom (Order d))) ^ k * X ^ b

open Polynomial in
def originLog (A B a : ℤ) (d T : ℕ) : Polynomial (Order d) :=
  (integralLog A B a T).map (Int.castRingHom (Order d))

open Polynomial in
def originCenter {m : ℕ} {d : ℕ} (T : Fin m → ℕ) (gridMultiplier : Order d)
    (p : Fin m → ℤ) (i : Fin m) : Order d :=
  (logLCM T i : Order d) * gridMultiplier * (p i : Order d)

open Polynomial in
def originClearedEntry {m : ℕ} (A B a : ℤ) (d S : ℕ) (T : Fin m → ℕ) (gridMultiplier : Order d)
    (p : Fin m → ℤ) (q : Fin m → ℕ) (s k b : ℕ) (β α : Fin m → ℕ) : Order d :=
  clearedEntry (originBase A B a d S k b)
    (fun i => C (originCenter T gridMultiplier p i))
    (fun i => C (q i : Order d) * originLog A B a d (T i)) s β α

open Polynomial in
theorem map_originClearedEntry {m : ℕ} (A B a : ℤ) (d S : ℕ) (T : Fin m → ℕ)
    (gridMultiplier : Order d) (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, q i ≠ 0)
    (s k b : ℕ) (β α : Fin m → ℕ) :
    orderCast d (originClearedEntry A B a d S T gridMultiplier p q s k b β α) =
      (∏ i, ((q i * logLCM T i : ℕ) : ℂ) ^ (α i - β i)) *
        entry A B a S T (orderCast d gridMultiplier) p q s k b β α := by
  classical
  have hmap : (orderCast d).comp (Int.castRingHom (Order d)) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hL (i : Fin m) :
      (originLog A B a d (T i)).map (orderCast d) =
        C (logLCM T i : ℂ) * logTrunc A B a (T i) := by
    rw [originLog, Polynomial.map_map, hmap]
    exact map_integralLog A B a (T i)
  have hshift (i : Fin m) :
      C ((logLCM T i : ℂ) * orderCast d gridMultiplier * (p i : ℂ)) +
        C (q i : ℂ) * (C (logLCM T i : ℂ) * logTrunc A B a (T i)) =
        C ((q i * logLCM T i : ℕ) : ℂ) *
          (C (LemniscateArithmetic.center (orderCast d gridMultiplier) (p i) (q i)) + logTrunc A B a (T i)) := by
    have hqC : (q i : ℂ) ≠ 0 := by exact_mod_cast hq i
    have hconst : ((q i * logLCM T i : ℕ) : ℂ) *
        LemniscateArithmetic.center (orderCast d gridMultiplier) (p i) (q i) =
          (logLCM T i : ℂ) * orderCast d gridMultiplier * (p i : ℂ) := by
      unfold LemniscateArithmetic.center
      push_cast
      field_simp
    rw [mul_add, ← map_mul, hconst]
    simp only [Nat.cast_mul, map_mul]
    ring
  have hbase : (originBase A B a d S k b).map (orderCast d) =
      baseTrunc A B a S ^ k * X ^ b := by
    simp only [originBase, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_map, hmap,
      map_X, baseTrunc]
  rw [originClearedEntry, clearedEntry, ← coeff_map, Polynomial.map_mul, hbase, Polynomial.map_prod]
  have hfactor (i : Fin m) :
      (C ((α i).choose (β i) : Order d) *
        (C (originCenter T gridMultiplier p i) + C (q i : Order d) * originLog A B a d (T i)) ^
          (α i - β i)).map (orderCast d) =
        C (((q i * logLCM T i : ℕ) : ℂ) ^ (α i - β i) * (α i).choose (β i)) *
          (C (LemniscateArithmetic.center (orderCast d gridMultiplier) (p i) (q i)) +
            logTrunc A B a (T i)) ^ (α i - β i) := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C, originCenter,
      (orderCast d).map_mul, _root_.map_natCast (orderCast d), _root_.map_intCast (orderCast d), hL]
    rw [hshift i, mul_pow]
    simp only [map_mul, map_pow]
    ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, ← map_prod, mul_left_comm, coeff_C_mul, Finset.prod_mul_distrib, entry]
  ring

end CmPeriodsRidout
