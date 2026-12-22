; Regression test for (a / c) * c / c == a / c at 64-bit
(set-logic QF_BV)
(set-info :status unsat)
(declare-const a (_ BitVec 64))
(assert
  (or
    (distinct (bvsdiv (bvmul (bvsdiv a (_ bv3 64)) (_ bv3 64)) (_ bv3 64))
              (bvsdiv a (_ bv3 64)))
    (distinct (bvsdiv (bvmul (bvsdiv a (_ bv18446744073709551613 64))
                             (_ bv18446744073709551613 64))
                      (_ bv18446744073709551613 64))
              (bvsdiv a (_ bv18446744073709551613 64)))
    (distinct (bvudiv (bvmul (bvudiv a (_ bv101 64)) (_ bv101 64)) (_ bv101 64))
              (bvudiv a (_ bv101 64)))))
(check-sat)
