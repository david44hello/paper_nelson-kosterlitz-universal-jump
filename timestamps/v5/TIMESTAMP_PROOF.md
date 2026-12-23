# Cryptographic Timestamp Proof — paper_nelson-kosterlitz-universal-jump (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nelson-kosterlitz-universal-jump (v5)`
- **Proof Package Generated:** `2026-12-23 22:35:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `daa8a2784f5a1a4533eefd6e74fdd7fce53c6f35f93a1b9788cd130cd6a26bed`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:35:17 UTC** (signed by DigiCert, serial `0x99728ED04341B0025620B50DD0AB9D80`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 22:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_nelson_kosterlitz_xy_v5.pdf` | 983,556 | `8b88f5b29d2cfc06937c614899997f8e7c8c5707fbcb25c11c4a769103a11d19` |
| `goel_nelson_kosterlitz_xy_v5.tex` | 235,603 | `8ddd6885ba243fec2336b370d87350e3edef40ff8f415bc2840b182f5b3f3413` |
| `goel_nelson_kosterlitz_xy_v5_source.zip` | 156,918 | `662891f302dd7385c65b2c58ffc7e948fbd7b87f6c688e1fdb165e6a8d09e762` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `daa8a2784f5a1a4533eefd6e74fdd7fce53c6f35f93a1b9788cd130cd6a26bed`) at **`2026-12-23 22:35:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_nelson_kosterlitz_xy_v5.pdf.tsr` certifies `goel_nelson_kosterlitz_xy_v5.pdf` (SHA-256 `8b88f5b29d2cfc06937c614899997f8e7c8c5707fbcb25c11c4a769103a11d19`) at **`2026-12-23 22:35:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `daa8a2784f5a1a4533eefd6e74fdd7fce53c6f35f93a1b9788cd130cd6a26bed`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_nelson_kosterlitz_xy_v5.pdf.ots` certifies `goel_nelson_kosterlitz_xy_v5.pdf` (SHA-256 `8b88f5b29d2cfc06937c614899997f8e7c8c5707fbcb25c11c4a769103a11d19`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582107
- **GitHub:** https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582107`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_nelson_kosterlitz_xy_v5.pdf` and `goel_nelson_kosterlitz_xy_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
