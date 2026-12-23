# Cryptographic Timestamp Proof — paper_nelson-kosterlitz-universal-jump (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nelson-kosterlitz-universal-jump (v4)`
- **Proof Package Generated:** `2026-12-23 03:44:25 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f7da4954ec81515c97427743e82e237404a156161c12f845e158dd7c10aa7f71`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:44:19 UTC** (signed by DigiCert, serial `0xACD13CED30FE87CE891BE09313F6C6EF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:44 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_nelson_kosterlitz_xy_v4_frozen.pdf` | 911,851 | `290519a9761a7967d8adbfb1eabbe2910f7bb80413e7045d9b43dd7bade211bf` |
| `goel_nelson_kosterlitz_xy_v4.tex` | 204,411 | `44e8c899d79ea56f824e90604ed35f55d8e2da4cd833d5107c17af13366a653a` |
| `goel_nelson_kosterlitz_xy_v4_source.zip` | 147,438 | `e64af2276f72ebff6e337bd9df6b92171594f3cffa971f96989fba07ef2b9f67` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f7da4954ec81515c97427743e82e237404a156161c12f845e158dd7c10aa7f71`) at **`2026-12-23 03:44:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_nelson_kosterlitz_xy_v4_frozen.pdf.tsr` certifies `goel_nelson_kosterlitz_xy_v4_frozen.pdf` (SHA-256 `290519a9761a7967d8adbfb1eabbe2910f7bb80413e7045d9b43dd7bade211bf`) at **`2026-12-23 03:44:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f7da4954ec81515c97427743e82e237404a156161c12f845e158dd7c10aa7f71`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_nelson_kosterlitz_xy_v4_frozen.pdf.ots` certifies `goel_nelson_kosterlitz_xy_v4_frozen.pdf` (SHA-256 `290519a9761a7967d8adbfb1eabbe2910f7bb80413e7045d9b43dd7bade211bf`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550904
- **GitHub:** https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550904`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_nelson_kosterlitz_xy_v4_frozen.pdf` and `goel_nelson_kosterlitz_xy_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
