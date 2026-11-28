/* max(x, y) + 8*y, compiled twice: once for plain RV64GC, once with Zba/Zbb. */
long f(long x, long y) {
  long m = x > y ? x : y;
  return m + y * 8;
}
